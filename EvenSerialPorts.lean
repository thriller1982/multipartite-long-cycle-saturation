import LowerEvenDoubleRoles

namespace LongCyclePartite
namespace LowerPath

theorem degree_roster_exhaust {V : Type} [BEq V] [LawfulBEq V]
    {R : V → V → Prop} {E : List (V×V)}
    (nd : E.Nodup) (orient : ∀ a b, (a,b)∈E → (b,a)∉E)
    (ir : ∀ e∈E,e.1≠e.2) (complete : ∀ a b, R a b ↔ (a,b)∈E ∨ (b,a)∈E)
    {x : V} {ns : List V} (nn : ns.Nodup)
    (ex : ∀ y∈ns, R x y) (cnt : degreeAt E x=ns.length) :
    ∀ y, R x y → y∈ns := by
  let L := neighborsIn E x
  have en : L.Nodup := neighborsIn_nodup nd orient x
  have llen : L.length=ns.length := (degree_eq_neighborsIn ir x).symm.trans cnt
  have mem : ∀ y, R x y → y∈L := fun y e => mem_neighborsIn.mpr ((complete _ _).mp e)
  intro y xy
  apply Classical.byContradiction
  intro no
  have n : (y::ns).Nodup := List.nodup_cons.mpr ⟨no,nn⟩
  have sub : ∀ {j}, j∈y::ns → j∈L := fun h =>
    (List.mem_cons.mp h).elim (fun e => e.symm ▸ mem y xy) (fun m => mem _ (ex _ m))
  have more := sub_length_left_nodup n @sub
  simp at more
  omega

theorem simple_two_exhaust {k n : Nat} {G : HostSubgraph k n}
    {A : CoreV k n → Prop} {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
    (Q : Skeleton G A vs es) {x u v : CoreV k n}
    (deg : degreeAt Q.simpleEdges x=2)
    (xu : Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x u)
    (xv : Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x v)
    (uv : u≠v) :
    ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x t → t=u ∨ t=v := by
  have ex := degree_roster_exhaust Q.simpleNd Q.simple_oriented Q.simple_not_loop Q.simpleAdj
    (ns:=[u,v]) (by simp [uv]) (by
      intro q qm
      simp at qm
      rcases qm with rfl|rfl
      · exact xu
      · exact xv) deg
  simpa using ex

theorem serial_run_distinct_ports {V : Type} [BEq V] [LawfulBEq V]
    {R : V → V → Prop} {A : V → Prop} (rob : Robust R A)
    {X : List V} (nd : X.Nodup) (all : ∀ x∈X,A x) (five : 5≤X.length)
    {a u v w b : V}
    (uA : A u) (uu : u≠v) (uw : u≠w) (vw : v≠w)
    (au : a≠u) (av : a≠v) (bw : b≠w) (bv : b≠v)
    (ua : R u a) (wb : R w b) (sym : ∀ {x y}, R x y → R y x)
    (U : ∀ t, R u t → t=v ∨ t=a)
    (C : ∀ t, R v t → t=u ∨ t=w)
    (W : ∀ t, R w t → t=v ∨ t=b) :
    a≠w ∧ b≠u ∧ a≠b := by
  have solveTriangle : a=w → False := by
    intro aw
    have uw' : R u w := aw ▸ ua
    have ub : u=b := (W u (sym uw')).resolve_left uu
    obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[u,v,w]) nd (by simp; omega)
    have qv : q≠v := fun h => qn (by simp [h])
    exact robust_closed_after_delete (S:=fun x => x=u ∨ x=w) rob uA (all q qm) uu qv
      (Or.inl rfl) (by intro h; rcases h with h|h <;> exact qn (by simp [h])) (by
        intro i j mi e jv
        rcases mi with rfl|rfl
        · exact Or.inr (((U j e.1).resolve_left jv).trans aw)
        · exact Or.inl (((W j e.1).resolve_left jv).trans ub.symm))
  have aw : a≠w := fun h => solveTriangle h
  have bu : b≠u := by
    intro bU
    have uw' : R u w := sym (bU ▸ wb)
    exact aw (((U w uw').resolve_left vw.symm).symm)
  have ab : a≠b := by
    intro eq
    obtain ⟨q,qm,qn⟩ := exists_outside_roster (r:=[a,u,v,w]) nd (by simp; omega)
    have qa : q≠a := fun h => qn (by simp [h])
    exact robust_closed_after_delete (S:=fun x => x=u ∨ x=v ∨ x=w) rob uA (all q qm)
      au.symm qa (Or.inl rfl) (by
        intro h
        rcases h with h|h|h <;> exact qn (by simp [h])) (by
      intro i j mi e ja
      rcases mi with rfl|rfl|rfl
      · exact Or.inr (Or.inl ((U j e.1).resolve_right ja))
      · exact (C j e.1).elim Or.inl (fun h => Or.inr (Or.inr h))
      · exact Or.inr (Or.inl ((W j e.1).resolve_right (fun h => ja (h.trans eq.symm)))))
  exact ⟨aw,bu,ab⟩

#print axioms degree_roster_exhaust
#print axioms serial_run_distinct_ports
end LowerPath
end LongCyclePartite