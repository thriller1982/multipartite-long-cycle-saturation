import TwinInflate

namespace LongCyclePartite.TwinTransfer
open LowerPath (EdgeEq)

variable {r s : Nat} (D : Base r s)

def Clean (len : Nat) (x y : Point r s) : Prop :=
  ∃ p : List (Point r s), p.Nodup ∧ chain (adj D) p ∧
    p.head?=some x ∧ p.getLast?=some y ∧ len≤p.length ∧
    Point.relayOne∉p ∧ Point.relayTwo∉p

theorem clean_forget {x y : Point r s} {len : Nat} (h : Clean D len x y) :
    longPath (adj D) len x y := by
  obtain ⟨p,nd,ch,h,t,lo,_,_⟩ := h
  exact ⟨p,nd,ch,h,t,lo⟩

theorem clean_weaken {x y : Point r s} {a b : Nat} (ab : a≤b) (h : Clean D b x y) :
    Clean D a x y := by
  obtain ⟨p,nd,ch,h,t,lo,n₁,n₂⟩ := h
  exact ⟨p,nd,ch,h,t,Nat.le_trans ab lo,n₁,n₂⟩

theorem clean_reverse {x y : Point r s} {len : Nat} (h : Clean D len x y) :
    Clean D len y x := by
  obtain ⟨p,nd,c,h,t,lo,n₁,n₂⟩ := h
  exact ⟨p.reverse,List.pairwise_reverse.mpr (nd.imp Ne.symm),chain_reverse (adj_sym D) _ c,
    by simpa [List.head?_reverse] using t,by simpa [List.getLast?_reverse] using h,
    by simpa using lo,fun a => n₁ (List.mem_reverse.mp a),fun a => n₂ (List.mem_reverse.mp a)⟩

private theorem label_not_relay (u : Bool) (i : Fin s) :
    midLabel D u i≠Point.relayOne ∧ midLabel D u i≠Point.relayTwo := by
  unfold midLabel
  split <;> constructor <;> intro e <;> cases e

private theorem label_false_spec (i : Fin s) : midLabel D false i=.mid i := by
  simp [midLabel]
private theorem label_true_special : midLabel D true (special D)=Point.twin := by
  simp [midLabel]

private theorem append_to_inflated {ok : Fin s → Prop} {use : Bool} {p : List (Fin r)} {x y : Fin r}
    (Q : Inflated D ok use p x y) (z : Point r s) (fresh : z∉Q.route)
    (edge : adj D (.old y) z) (n₁ : z≠.relayOne) (n₂ : z≠.relayTwo) :
    Clean D (2*p.length) (.old x) z := by
  have relay := inflated_no_relay D Q
  have nd := Alternating.nodup_add_last Q.route z fresh Q.nodup
  have ch := chain_append_one Q.follows Q.last edge
  have h : (Q.route++[z]).head?=some (.old x) := by
    cases e : Q.route with
    | nil => have bad := Q.first; simp [e] at bad
    | cons a t => simpa [e] using Q.first
  have l : (Q.route++[z]).getLast?=some z := by rw [List.getLast?_append]; rfl
  exact ⟨Q.route++[z],nd,ch,h,l,by simp [Q.size]; omega,
    by simp [relay.1,Ne.symm n₁],by simp [relay.2,Ne.symm n₂]⟩

private theorem wrap_inflated {ok : Fin s → Prop} {use : Bool} {p : List (Fin r)} {x y : Fin r}
    (Q : Inflated D ok use p x y) (u v : Point r s) (uf : u∉Q.route) (vf : v∉Q.route)
    (uv : u≠v) (ex : adj D u (.old x)) (ey : adj D (.old y) v)
    (un₁ : u≠.relayOne) (un₂ : u≠.relayTwo) (vn₁ : v≠.relayOne) (vn₂ : v≠.relayTwo) :
    Clean D (2*p.length+1) u v := by
  let L := Q.route++[v]
  have no : u∉L := by simp [L,uf,uv]
  have nd : L.Nodup := Alternating.nodup_add_last Q.route v vf Q.nodup
  have c : chain (adj D) L := chain_append_one Q.follows Q.last ey
  have h : L.head?=some (.old x) := by
    cases e : Q.route with
    | nil => have bad := Q.first; simp [e] at bad
    | cons a t => simpa [L,e] using Q.first
  have endL : L.getLast?=some v := by simp [L,List.getLast?_append]
  have relay := inflated_no_relay D Q
  exact ⟨u::L,List.nodup_cons.mpr ⟨no,nd⟩,chain_prepend c h ex,rfl,
    by rw [List.getLast?_cons,endL]; rfl,by simp [L,Q.size]; omega,
    by simp [L,relay.1,Ne.symm un₁,Ne.symm vn₁],by simp [L,relay.2,Ne.symm un₂,Ne.symm vn₂]⟩

private theorem old_path_to_label {i : Fin s} {x y : Fin r} (use : Bool)
    (endOn : on D i y) {d : Nat} (p : longPath (omitOne D i) d x y) :
    Clean D (2*d) (.old x) (midLabel D use i) := by
  obtain ⟨p,nd,c,h,t,lo⟩ := p
  obtain ⟨Q⟩ := inflate D false p nd c h t
  have fresh : midLabel D use i∉Q.route := by
    unfold midLabel
    split
    · exact inflated_no_point_if_no_label D Q (by intro u e; cases e)
        (fun j _ h => no_twin_label_false D j h.symm)
    · exact inflated_avoid_mid D Q (show ¬i≠i from fun h => h rfl)
  have no := label_not_relay D use i
  exact clean_weaken D (by omega) (append_to_inflated D Q _ fresh (labeled_edge D endOn) no.1 no.2)

theorem clean_old_near (P : Paths D) (use : Bool) {i : Fin s} {x : Fin r} (near : on D i x) :
    Clean D (2*r-2) (.old x) (midLabel D use i) := by
  obtain ⟨y,ym,p⟩ := P.old_edge_near i x near
  have h := old_path_to_label D use ym p
  exact clean_weaken D (by have := D.fewOld; omega) h

theorem clean_old_far (P : Paths D) (use : Bool) {i : Fin s} {x : Fin r} (far : ¬on D i x) :
    Clean D (2*r) (.old x) (midLabel D use i) := by
  obtain ⟨y,ym,p⟩ := P.old_edge_far i x far
  exact old_path_to_label D use ym p

theorem clean_old_any (P : Paths D) (use : Bool) (i : Fin s) (x : Fin r) :
    Clean D (2*r-2) (.old x) (midLabel D use i) := by
  by_cases near : on D i x
  · exact clean_old_near D P use near
  · exact clean_weaken D (by omega) (clean_old_far D P use near)

theorem clean_base_mids (P : Paths D) {i j : Fin s} (ne : i≠j) :
    Clean D (2*r-1) (.mid i) (.mid j) := by
  obtain ⟨x,y,xm,ym,p,nd,c,h,t,lo⟩ := P.edge_edge i j ne
  obtain ⟨Q⟩ := inflate D false p nd c h t
  have a : Point.mid i∉Q.route := inflated_avoid_mid D Q (fun e => e.1 rfl)
  have b : Point.mid j∉Q.route := inflated_avoid_mid D Q (fun e => e.2 rfl)
  apply clean_weaken D (b:=2*p.length+1) (by have := D.fewOld; omega)
  exact wrap_inflated D Q (.mid i) (.mid j) a b (fun e => ne (Point.mid.inj e)) xm ym
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)

theorem clean_special_base (P : Paths D) (use : Bool) {i : Fin s} (ne : i≠special D) :
    Clean D (2*r) (midLabel D use (special D)) (.mid i) := by
  obtain ⟨x,xon,xnot⟩ := find_external_endpoint D ne.symm
  obtain ⟨y,yon,p,nd,c,h,t,lo⟩ := P.old_edge_far i x xnot
  obtain ⟨Q⟩ := inflate D (!use) p nd c h t
  have rep : midLabel D use (special D)∉Q.route := by
    cases use
    · have hOne := label_false_spec D (special D)
      rw [hOne]
      exact inflated_no_point_if_no_label D Q (by intro z e; cases e)
        (fun j _ e => no_original_special_label_true D j e.symm)
    · have hOne := label_true_special D
      rw [hOne]
      exact inflated_no_point_if_no_label D Q (by intro z e; cases e)
        (fun j _ e => no_twin_label_false D j e.symm)
  have ordinary : Point.mid i∉Q.route := inflated_avoid_mid D Q (fun e => e rfl)
  have distinct : midLabel D use (special D)≠Point.mid i := fun e => ne (label_mid_low D e).symm
  have rel := label_not_relay D use (special D)
  exact clean_weaken D (by omega)
    (wrap_inflated D Q _ _ rep ordinary distinct (adj_sym D (labeled_edge D xon)) yon rel.1 rel.2
      (by intro e; cases e) (by intro e; cases e))

theorem clean_special_twin (P : Paths D) :
    Clean D (2*r-1) (.mid (special D)) .twin := by
  let e := special D
  let x := (D.endpoints e).1
  obtain ⟨y,yon,p,nd,c,h,t,lo⟩ := P.old_edge_near e x (Or.inl rfl)
  obtain ⟨Q⟩ := inflate D false p nd c h t
  have a : Point.mid e∉Q.route := inflated_avoid_mid D Q (fun q => q rfl)
  have b : Point.twin∉Q.route := inflated_no_point_if_no_label D Q (by intro z e; cases e)
    (fun j _ h => no_twin_label_false D j h.symm)
  exact clean_weaken D (by have := D.fewOld; omega)
    (wrap_inflated D Q _ _ a b (by intro h; cases h) (show on D e x from Or.inl rfl) yon
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))

#print axioms clean_old_far
#print axioms clean_base_mids
#print axioms clean_special_base
#print axioms clean_special_twin
end LongCyclePartite.TwinTransfer