import LowerDegree

namespace LongCyclePartite
namespace LowerPath
variable {V C : Type}

theorem cross_edge_product [BEq V] [LawfulBEq V]
    {A B : List V} {es : List (V×V)}
    (an : A.Nodup) (bn : B.Nodup) (en : es.Nodup)
    (disj : ∀ x∈A, x∉B)
    (cross : ∀ a∈A, ∀ b∈B, (a,b)∈es ∨ (b,a)∈es) :
    A.length*B.length ≤ es.length := by
  classical
  let orient := fun e : V×V => if e∈es then e else (e.2,e.1)
  let pairs := EdgeLists.prod A B
  let shot := pairs.map orient
  have nodup : shot.Nodup := by
    change List.Pairwise (fun i j => i≠j) (pairs.map orient)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (EdgeLists.prod_nd an bn)
    intro a b am bm ne eq
    obtain ⟨x,y⟩ := a
    obtain ⟨u,v⟩ := b
    have ax := EdgeLists.prod_mem.mp am
    have bu := EdgeLists.prod_mem.mp bm
    by_cases hx : (x,y)∈es <;>
      by_cases hy : (u,v)∈es <;> simp [orient,hx,hy] at eq
    · exact ne (Prod.ext eq.1 eq.2)
    · exact disj x ax.1 (by rw [eq.1]; exact bu.2)
    · exact disj u bu.1 (by rw [←eq.1]; exact ax.2)
    · exact ne (Prod.ext eq.2 eq.1)
  have subset : ∀ {e}, e∈shot → e∈es := by
    intro e em
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp em
    have pr := EdgeLists.prod_mem.mp hp
    have go := cross a pr.1 b pr.2
    by_cases hc : (a,b)∈es
    · simpa [orient,hc] using hc
    · simpa [orient,hc] using go.resolve_left hc
  have bound := EdgeLists.subLength nodup en @subset
  simpa [shot,pairs] using bound

theorem two_members_length [BEq V] [LawfulBEq V] {l : List V} (nd : l.Nodup)
    {x y : V} (xm : x∈l) (ym : y∈l) (ne : x≠y) : 2≤l.length := by
  have n2 : ([x,y] : List V).Nodup := by simp [ne]
  have sub : ∀ {z}, z∈([x,y] : List V) → z∈l := by
    intro z h
    simp at h
    rcases h with rfl|rfl
    · exact xm
    · exact ym
  exact EdgeLists.subLength n2 nd @sub

theorem product_two_lower {a b : Nat} (ha : 2≤a) (hb : 2≤b) :
    2*(a+b-2)≤a*b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hb
  have eq : 2+d+(2+e)-2=2+d+e := by omega
  rw [eq]
  simp only [Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm d 2]
  omega

theorem complete_part_cost [BEq V] [LawfulBEq V] [DecidableEq C]
    {vs : List V} {es : List (V×V)} (vn : vs.Nodup) (en : es.Nodup)
    (size : 4≤vs.length) (color : V → C)
    (wide : ∀ x∈vs, ∃ y∈vs, ∃ z∈vs, y≠z ∧ color x≠color y ∧ color x≠color z)
    (complete : ∀ x∈vs, ∀ y∈vs, color x≠color y → (x,y)∈es ∨ (y,x)∈es) :
    2*(vs.length-2)≤es.length := by
  classical
  by_cases same : ∃ x∈vs, ∃ y∈vs, x≠y ∧ color x=color y
  · obtain ⟨x,xm,y,ym,ne,eq⟩ := same
    let a := fun u => decide (color u=color x)
    let A := vs.filter a
    let B := vs.filter (fun u => !(a u))
    have vnA : A.Nodup := vn.filter _
    have vnB : B.Nodup := vn.filter _
    have am {u : V} : u∈A ↔ u∈vs ∧ color u=color x := by simp [A,a]
    have bm {u : V} : u∈B ↔ u∈vs ∧ color u≠color x := by simp [B,a]
    have A2 : 2≤A.length := two_members_length vnA (am.mpr ⟨xm,rfl⟩) (am.mpr ⟨ym,eq.symm⟩) ne
    obtain ⟨u,um,v,vm,un,cu,cv⟩ := wide x xm
    have B2 : 2≤B.length := two_members_length vnB (bm.mpr ⟨um,cu.symm⟩)
      (bm.mpr ⟨vm,cv.symm⟩) un
    have disj : ∀ u∈A, u∉B := fun u ha hb => (bm.mp hb).2 (am.mp ha).2
    have ij : ∀ u∈A, ∀ v∈B, (u,v)∈es ∨ (v,u)∈es := by
      intro u hu v hv
      have aa := am.mp hu
      have bb := bm.mp hv
      exact complete u aa.1 v bb.1 (fun e => bb.2 (e.symm.trans aa.2))
    have lo := cross_edge_product vnA vnB en disj ij
    have eqL : A.length+B.length=vs.length :=
      by simpa [A,B,a] using (List.filter_append_perm a vs).length_eq
    rw [←eqL]
    exact Nat.le_trans (product_two_lower A2 B2) lo
  · cases vs with
    | nil => simp at size
    | cons x q =>
      cases q with
      | nil => simp at size
      | cons y q =>
        obtain ⟨nx,nt⟩ := List.nodup_cons.mp vn
        obtain ⟨ny,nn⟩ := List.nodup_cons.mp nt
        have A2 : 2≤([x,y] : List V).length := by simp
        have Q2 : 2≤q.length := by simp at size; omega
        have A' : ([x,y] : List V).Nodup := by
          exact List.nodup_cons.mpr ⟨fun h => nx ((by simpa using h : x=y) ▸ List.mem_cons_self _ _),by simp⟩
        have disj : ∀ a∈([x,y] : List V), a∉q := by
          intro a hm hh
          simp at hm
          rcases hm with rfl|rfl
          · exact nx (List.mem_cons_of_mem _ hh)
          · exact ny hh
        have ij : ∀ u∈([x,y] : List V), ∀ v∈q, (u,v)∈es ∨ (v,u)∈es := by
          intro u um v vm
          have uin : u∈x::y::q := by
            simp at um
            rcases um with rfl|rfl <;> simp
          have vin : v∈x::y::q := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ vm)
          apply complete u uin v vin
          intro e
          exact same ⟨u,uin,v,vin,(fun he => disj u um (he ▸ vm)),e⟩
        have lo := cross_edge_product A' nn en disj ij
        have bound := Nat.le_trans (product_two_lower A2 Q2) lo
        simp at bound ⊢
        omega

theorem small_block_complete {k n ell : Nat}
    (G : HostSubgraph k n) (sat : saturated G ell)
    {inside : Vertex k n → Prop} (maximal : MaximalRobust G.adj inside)
    {vs : List (Vertex k n)} (nd : vs.Nodup) (all : ∀ x, inside x → x∈vs)
    (size : vs.length<ell) {a b : Vertex k n}
    (ai : inside a) (bi : inside b) (cross : a.1≠b.1) : G.adj a b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,pn,cp,hs,he,len⟩ := paths_of_added_cycle G.symmetric sat.1 (sat.2 _ _ cross no)
  have sub := maximal_robust_contains_path G.symmetric maximal pn cp hs he ai bi
  have h := EdgeLists.subLength pn nd (fun {x} hm => all x (sub x hm))
  omega

#print axioms cross_edge_product
#print axioms complete_part_cost
#print axioms small_block_complete
end LowerPath
end LongCyclePartite