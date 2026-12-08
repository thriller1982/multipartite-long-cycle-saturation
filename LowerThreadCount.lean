import LowerIncidences

namespace LongCyclePartite
namespace LowerPath

section Partition
variable {V : Type} [BEq V] [LawfulBEq V]

def edgeBoth (f : V → Bool) (E : List (V×V)) : List (V×V) :=
  E.filter (fun e => f e.1 && f e.2)
def edgeNeither (f : V → Bool) (E : List (V×V)) : List (V×V) :=
  E.filter (fun e => !f e.1 && !f e.2)
def edgeMixed (f : V → Bool) (E : List (V×V)) : List (V×V) :=
  E.filter (fun e => f e.1 != f e.2)

theorem edge_partition (f : V → Bool) (E : List (V×V)) :
    E.length=(edgeNeither f E).length+(edgeMixed f E).length+(edgeBoth f E).length := by
  induction E with
  | nil => rfl
  | cons e t ih =>
    cases a : f e.1 <;> cases b : f e.2 <;>
      simp [edgeNeither,edgeMixed,edgeBoth,a,b] at ih ⊢ <;> omega

theorem sum_hit_roster {Y : List V} (nd : Y.Nodup) (x : V)
    (f : V → Bool) (support : ∀ z, f z → z∈Y)
    (select : ∀ z∈Y, f z) :
    (Y.map (fun y => hit y x)).sum = highBit f x := by
  cases t : f x with
  | false =>
    have nx : x∉Y := fun m => Bool.noConfusion (t.symm.trans (select x m))
    simpa [highBit,t] using sum_hit_absent nx
  | true =>
    simpa [highBit,t] using sum_hit_present nd (support x t)

theorem degree_on_side {Y : List V} (nd : Y.Nodup) (f : V → Bool)
    (support : ∀ z, f z → z∈Y) (select : ∀ z∈Y, f z) (E : List (V×V)) :
    (Y.map (degreeAt E)).sum = (edgeMixed f E).length+2*(edgeBoth f E).length := by
  induction E with
  | nil =>
    have z : ∀ (T : List V), (T.map (degreeAt ([] : List (V×V)))).sum=0 := by
      intro T
      induction T with
      | nil => rfl
      | cons x q ih => simpa [degreeAt] using ih
    simpa [edgeMixed,edgeBoth] using z Y
  | cons e t ih =>
    have eq : degreeAt (e::t) = (fun x => (hit x e.1+hit x e.2)+degreeAt t x) := rfl
    rw [eq,sum_add_map,sum_add_map,sum_hit_roster nd _ f support select,
      sum_hit_roster nd _ f support select,ih]
    cases a : f e.1 <;> cases b : f e.2 <;>
      simp [edgeBoth,edgeMixed,highBit,a,b] <;> omega

private theorem linked_serial_sum (f : V → Bool) (xs : List V) :
    (xs.map (highBit f)).sum = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons a t ih => rw [high_cons_length]; simp [ih]

theorem sum_constant_roster (Y : List V) (f : V → Nat) (q : Nat)
    (eq : ∀ y∈Y, f y=q) : (Y.map f).sum=q*Y.length := by
  induction Y with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,eq y (by simp),
      ih (fun z hz => eq z (List.mem_cons_of_mem _ hz)),List.length_cons,Nat.mul_succ]
    omega

theorem single_double_edges_count {R : V → V → Prop} {E : List (V×V)}
    (nd : E.Nodup) (o : ∀ a b, (a,b)∈E → (b,a)∉E)
    (nr : ∀ e∈E,e.1≠e.2) (complete : ∀ x y, R x y ↔ (x,y)∈E ∨ (y,x)∈E)
    {Y : List V} (yn : Y.Nodup) (f : V → Bool)
    (support : ∀ z, f z → z∈Y) (select : ∀ z∈Y, f z)
    (low : ∀ z∈Y, LowAt R z) (sym : ∀ {x y}, R x y → R y x)
    (unique : ∀ {x y z}, x∈Y → y∈Y → z∈Y → R y x → R y z → x=z) :
    ∃ (S : List V) (D : List (V×V)),
      S = Y.filter (fun v => (neighborsIn D v).isEmpty) ∧ D=edgeBoth f E ∧
      (∀ y∈S, ∀ z∈Y, ¬R y z) ∧
      (∀ y∈Y, (∀ z∈Y, ¬R y z) → y∈S) ∧
      Y.length=S.length+2*D.length ∧
      E.length=(edgeNeither f E).length+S.length+D.length+Y.length := by
  let D := edgeBoth f E
  let linked := fun y => !(neighborsIn D y).isEmpty
  let S := Y.filter (fun y => !linked y)
  let T := Y.filter linked
  have em {a b : V} : (a,b)∈D ↔ (a,b)∈E ∧ a∈Y ∧ b∈Y := by
    constructor
    · intro h
      obtain ⟨e,g⟩ := List.mem_filter.mp h
      simp only [Bool.and_eq_true] at g
      exact ⟨e,support _ g.1,support _ g.2⟩
    · rintro ⟨h,ha,hb⟩
      exact List.mem_filter.mpr ⟨h,by simp [select _ ha,select _ hb]⟩
  have dnd : D.Nodup := nd.filter _
  have dor : ∀ a b, (a,b)∈D → (b,a)∉D :=
    fun a b ha hb => o a b (em.mp ha).1 (em.mp hb).1
  have dnr : ∀ e∈D,e.1≠e.2 := by
    intro e eh
    obtain ⟨a,b⟩ := e
    exact nr _ (em.mp eh).1
  have matchMem {y z : V} : z∈neighborsIn D y ↔ R y z ∧ y∈Y ∧ z∈Y := by
    constructor
    · intro h
      rcases mem_neighborsIn.mp h with l|r
      · obtain ⟨ea,ya,za⟩ := em.mp l
        exact ⟨(complete _ _).mpr (Or.inl ea),ya,za⟩
      · obtain ⟨ea,za,ya⟩ := em.mp r
        exact ⟨(complete _ _).mpr (Or.inr ea),ya,za⟩
    · rintro ⟨h,ya,za⟩
      rcases (complete _ _).mp h with l|r
      · exact mem_neighborsIn.mpr (Or.inl (em.mpr ⟨l,ya,za⟩))
      · exact mem_neighborsIn.mpr (Or.inr (em.mpr ⟨r,za,ya⟩))
  have small : ∀ y, (neighborsIn D y).length≤1 := by
    intro y
    cases t : neighborsIn D y with
    | nil => simp
    | cons a r =>
      have ar : a∈neighborsIn D y := by simp [t]
      obtain ⟨ya,ym,am⟩ := matchMem.mp ar
      have ao := (List.nodup_cons.mp (t ▸ neighborsIn_nodup dnd dor y)).1
      cases r with
      | nil => simp
      | cons b r =>
        have br : b∈neighborsIn D y := by simp [t]
        obtain ⟨yb,_,bm⟩ := matchMem.mp br
        have ab := unique am ym bm ya yb
        exact False.elim (ao (by simp [ab]))
  have nd_eq : ∀ y, degreeAt D y = highBit linked y := by
    intro y
    rw [degree_eq_neighborsIn dnr]
    have h := small y
    cases g : neighborsIn D y with
    | nil => simp [linked,highBit,g]
    | cons a t =>
      cases t with
      | nil => simp [linked,highBit,g]
      | cons b r =>
        simp [g] at h
  have dsum := degree_sum yn D (fun e eh => by
    obtain ⟨a,b⟩ := e
    exact (em.mp eh).2)
  have ss := linked_serial_sum linked Y
  rw [funext nd_eq,ss] at dsum
  change T.length=2*D.length at dsum
  have ssplit : S.length+T.length=Y.length := by
    simpa [S,T,Nat.add_comm] using (List.filter_append_perm linked Y).length_eq
  have two := degree_on_side yn f support select E
  rw [sum_constant_roster Y (degreeAt E) 2 (fun y ym => degree_low_exact nd o nr complete (low y ym))] at two
  have all := edge_partition f E
  refine ⟨S,D,?_,rfl,?_,?_,by omega,?_⟩
  · simp [S,linked]
  · intro y ys z zm h
    obtain ⟨ym,yisol⟩ := List.mem_filter.mp ys
    have hz : z∈neighborsIn D y := matchMem.mpr ⟨h,ym,zm⟩
    have eq : (neighborsIn D y).isEmpty=true := by simpa [linked] using yisol
    cases g : neighborsIn D y <;> simp [g] at hz eq
  · intro y ym iso
    apply List.mem_filter.mpr
    refine ⟨ym,?_⟩
    have h : neighborsIn D y=[] := by
      cases g : neighborsIn D y with
      | nil => rfl
      | cons a t =>
        have hm : a∈neighborsIn D y := by simp [g]
        obtain ⟨adj,_,am⟩ := matchMem.mp hm
        exact False.elim (iso a am adj)
    simp [linked,h]
  · change 2*Y.length=(edgeMixed f E).length+2*D.length at two
    change E.length=(edgeNeither f E).length+(edgeMixed f E).length+D.length at all
    omega

end Partition

#print axioms degree_on_side
#print axioms single_double_edges_count
end LowerPath
end LongCyclePartite