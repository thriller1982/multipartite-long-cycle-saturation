import FlowerAgreement
import FlowerQModel

namespace LongCyclePartite.FlowerBase
open LowerPath (EdgeEq mem_first)
open FlowerCertificates (adjacent markedEdge edgeKey legal legalOne on)

def toOld {m : Nat} (hm : 5≤m) (u : Nat) : Fin (4*m) :=
  ⟨u%(4*m),Nat.mod_lt _ (by omega)⟩

theorem toOld_val {m : Nat} (hm : 5≤m) {u : Nat} (h : u<4*m) :
    (toOld hm u).val=u := Nat.mod_eq_of_lt h

theorem edgeKey_symm (u v : Nat) : edgeKey u v=edgeKey v u := by
  by_cases eq : u=v
  · subst v
    rfl
  · by_cases uv : u<v
    · have h : ¬v<u := by omega
      simp [edgeKey,uv,h]
    · have h : v<u := by omega
      simp [edgeKey,uv,h]

private theorem key_of_finite_edge {m : Nat} {u v : Fin (4*m)} {i : Fin (6*m)}
    (o : EdgeEq u v (endpointMap i)) :
    edgeKey u.val v.val=markedEdge m (column i) (kind i) := by
  rcases o with ⟨uE,vE⟩|⟨uE,vE⟩
  · rw [uE,vE]
    exact marked_ends_exact i
  · rw [uE,vE,edgeKey_symm]
    exact marked_ends_exact i

private theorem toOld_legal_one {m : Nat} (hm : 5≤m)
    (i : Fin (6*m)) {a b : Nat} (am : a<4*m) (bm : b<4*m)
    (lc : legalOne m (markedEdge m (column i) (kind i)) a b=true) :
    TwinTransfer.omitOne (flowerBase hm) i (toOld hm a) (toOld hm b) := by
  have pair : adjacent m a b=true ∧ edgeKey a b≠markedEdge m (column i) (kind i) := by
    simpa [legalOne] using lc
  have adjTo : adjacent m (toOld hm a).val (toOld hm b).val=true := by
    simpa only [toOld_val hm am,toOld_val hm bm] using pair.1
  obtain ⟨j,key⟩ := adjacency_to_flower_edge hm adjTo
  have ev := key_of_finite_edge key
  rw [toOld_val hm am,toOld_val hm bm] at ev
  exact ⟨j,fun e => pair.2 (e ▸ ev),key⟩

private theorem toOld_legal_two {m : Nat} (hm : 5≤m)
    (i j : Fin (6*m)) {a b : Nat} (am : a<4*m) (bm : b<4*m)
    (lc : legal m (markedEdge m (column i) (kind i)) (markedEdge m (column j) (kind j)) a b=true) :
    TwinTransfer.omitTwo (flowerBase hm) i j (toOld hm a) (toOld hm b) := by
  have trip : adjacent m a b=true ∧ edgeKey a b≠markedEdge m (column i) (kind i) ∧
        edgeKey a b≠markedEdge m (column j) (kind j) := by
    simpa [legal,and_assoc] using lc
  have adjTo : adjacent m (toOld hm a).val (toOld hm b).val=true := by
    simpa only [toOld_val hm am,toOld_val hm bm] using trip.1
  obtain ⟨k,key⟩ := adjacency_to_flower_edge hm adjTo
  have ev := key_of_finite_edge key
  rw [toOld_val hm am,toOld_val hm bm] at ev
  exact ⟨k,⟨fun e => trip.2.1 (e ▸ ev),fun e => trip.2.2 (e ▸ ev)⟩,key⟩

private theorem node_map_chain {V W : Type} {R : V→V→Prop} {S : W→W→Prop}
    (f : V→W) {A : V→Prop} (impl : ∀ {a b}, A a → A b → R a b → S (f a) (f b))
    {l : List V} (c : chain R l) (inside : ∀ x∈l,A x) : chain S (l.map f) := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      exact ⟨impl (inside a (by simp)) (inside b (by simp)) c.1,
        ih c.2 (fun x m => inside x (List.mem_cons_of_mem _ m))⟩

theorem finite_marked_one_path {m : Nat} (hm : 5≤m) (i : Fin (6*m))
    {u v d : Nat} {p : List Nat} (pn : p.Nodup)
    (f : p.head?=some u) (l : p.getLast?=some v) (lo : d≤p.length)
    (inP : ∀ x∈p,x<4*m)
    (c : chain (fun a b => legalOne m (markedEdge m (column i) (kind i)) a b=true) p) :
    longPath (TwinTransfer.omitOne (flowerBase hm) i) d (toOld hm u) (toOld hm v) := by
  have nd : (p.map (toOld hm)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pn
    intro x y xm ym ne eq
    exact ne ((toOld_val hm (inP x xm)).symm.trans ((congrArg Fin.val eq).trans (toOld_val hm (inP y ym)))) 
  exact ⟨p.map (toOld hm),nd,node_map_chain (toOld hm) (fun a b e=> toOld_legal_one hm i a b e) c inP,
    by simpa [List.head?_map,f],by simpa [List.getLast?_map,l],by simpa using lo⟩

theorem finite_marked_two_path {m : Nat} (hm : 5≤m) (i j : Fin (6*m))
    {u v d : Nat} {p : List Nat} (pn : p.Nodup)
    (f : p.head?=some u) (l : p.getLast?=some v) (lo : d≤p.length)
    (inP : ∀ x∈p,x<4*m)
    (c : chain (fun a b => legal m (markedEdge m (column i) (kind i))
      (markedEdge m (column j) (kind j)) a b=true) p) :
    longPath (TwinTransfer.omitTwo (flowerBase hm) i j) d (toOld hm u) (toOld hm v) := by
  have nd : (p.map (toOld hm)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pn
    intro x y xm ym ne eq
    exact ne ((toOld_val hm (inP x xm)).symm.trans ((congrArg Fin.val eq).trans (toOld_val hm (inP y ym)))) 
  exact ⟨p.map (toOld hm),nd,node_map_chain (toOld hm) (fun a b e=> toOld_legal_two hm i j a b e) c inP,
    by simpa [List.head?_map,f],by simpa [List.getLast?_map,l],by simpa using lo⟩

#print axioms finite_marked_one_path
#print axioms finite_marked_two_path
end LongCyclePartite.FlowerBase