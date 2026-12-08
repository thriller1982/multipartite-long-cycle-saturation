import LowerThreadRoster

namespace LongCyclePartite
namespace LowerPath

inductive ThreadKey (V : Type) where
  | direct (e : V×V)
  | singleton (p : V)
  | double (e : V×V)
deriving DecidableEq

structure ThreadEnds (V : Type) where
  a : V
  b : V
  nearA : V
  nearB : V
deriving DecidableEq

def ThreadEnds.pair {V : Type} (e : ThreadEnds V) : V×V := (e.a,e.b)

inductive LocalThread {V : Type} (R : V → V → Prop) : ThreadKey V → ThreadEnds V → Prop
  | direct {a b} : R a b → a≠b → ¬LowAt R a → ¬LowAt R b →
      LocalThread R (.direct (a,b)) ⟨a,b,b,a⟩
  | singleton {a b z} : R a z → R z b → a≠b →
      LowAt R z → ¬LowAt R a → ¬LowAt R b →
      NeighborPair R z a b → LocalThread R (.singleton z) ⟨a,b,z,z⟩
  | double {a b z w} : R a z → R z w → R w b → a≠b →
      LowAt R z → LowAt R w → ¬LowAt R a → ¬LowAt R b →
      NeighborPair R z a w → NeighborPair R w z b → R a b →
      LocalThread R (.double (z,w)) ⟨a,b,z,w⟩

theorem localThread_distinct {V : Type} {R : V → V → Prop} {k : ThreadKey V} {e : ThreadEnds V}
    (h : LocalThread R k e) : e.a≠e.b := by
  cases h with
  | direct _ h _ _ => exact h
  | singleton _ _ h _ _ _ _ => exact h
  | double _ _ _ h _ _ _ _ _ _ _ => exact h

theorem localThread_near {V : Type} {R : V → V → Prop} {k : ThreadKey V} {e : ThreadEnds V}
    (sym : ∀ {u v}, R u v → R v u)
    (h : LocalThread R k e) : R e.a e.nearA ∧ R e.b e.nearB := by
  cases h with
  | direct h _ _ _ => exact ⟨h,sym h⟩
  | singleton a b _ _ _ _ _ => exact ⟨a,sym b⟩
  | double a _ b _ _ _ _ _ _ _ _ => exact ⟨a,sym b⟩

theorem localThread_high {V : Type} {R : V → V → Prop} {k : ThreadKey V} {e : ThreadEnds V}
    (h : LocalThread R k e) : ¬LowAt R e.a ∧ ¬LowAt R e.b := by
  cases h with
  | direct _ _ a b => exact ⟨a,b⟩
  | singleton _ _ _ _ a b _ => exact ⟨a,b⟩
  | double _ _ _ _ _ _ a b _ _ _ => exact ⟨a,b⟩

theorem localThread_contract {V : Type} {R : V → V → Prop} {k : ThreadKey V} {e : ThreadEnds V}
    (h : LocalThread R k e) : Contract R (LowAt R) e.a e.b := by
  have n := localThread_distinct h
  have hi := localThread_high h
  refine ⟨hi.1,hi.2,n,?_⟩
  cases h with
  | direct h _ _ _ => exact Or.inl h
  | singleton a b _ l _ _ _ => exact Or.inr (Or.inl ⟨_,l,a,b⟩)
  | double a c b _ l r _ _ _ _ _ => exact Or.inr (Or.inr ⟨_,_,l,r,a,c,b⟩)

def threadKeys {V : Type} (direct : List (V×V)) (single : List V) (double : List (V×V)) :
    List (ThreadKey V) :=
  direct.map ThreadKey.direct ++ single.map ThreadKey.singleton ++ double.map ThreadKey.double

theorem threadKeys_nodup {V : Type} {direct : List (V×V)} {single : List V} {double : List (V×V)}
    (dn : direct.Nodup) (sn : single.Nodup) (tn : double.Nodup) :
    (threadKeys direct single double).Nodup := by
  have d := EdgeLists.map_nd (@ThreadKey.direct V) (fun e => ThreadKey.direct.inj e) dn
  have s := EdgeLists.map_nd (@ThreadKey.singleton V) (fun e => ThreadKey.singleton.inj e) sn
  have t := EdgeLists.map_nd (@ThreadKey.double V) (fun e => ThreadKey.double.inj e) tn
  unfold threadKeys
  apply EdgeLists.append_nd (EdgeLists.append_nd d s ?_) t
  · intro a ha b hb eq
    rcases List.mem_append.mp ha with da|sa
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp da
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
      cases eq
    · obtain ⟨f,_,rfl⟩ := List.mem_map.mp sa
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
      cases eq
  · intro a ha b hb eq
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hb
    cases eq

theorem actual_local_threads_exist {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 5≤ell)
    {A : Vertex k n → Prop} (bm : MaximalRobust G.adj A)
    {vs : List (Vertex k n)} (vn : vs.Nodup) (all : ∀ x, x∈vs)
    (size : 5≤(insideList vs A).length)
    {es : List (Vertex k n×Vertex k n)} (exactE : ExactEdges G es) :
    ∃ (S : List (Vertex k n)), let H := edgeNeither (blockLowBit G A) (edgeInsideList es A)
      let D := doubleEdges G A es
      let F := threadKeys H S D
      S = (lowList G A vs).filter (fun x => (neighborsIn D x).isEmpty) ∧
      F.Nodup ∧ (∀ t∈F, ∃ d, LocalThread (Induced G.adj A) t d) ∧
      (edgeInsideList es A).length+(highListOf G A vs).length=F.length+(insideList vs A).length := by
  classical
  let B := Induced G.adj A
  let H := edgeNeither (blockLowBit G A) (edgeInsideList es A)
  let D := doubleEdges G A es
  obtain ⟨S,eqS,iso,_,_,rank⟩ := actual_thread_roster_counts sat el bm vn all size exactE
  let F := threadKeys H S D
  have ndH : H.Nodup := (edge_inside_nd exactE.1 _).filter _
  have ndD : D.Nodup := (edge_inside_nd exactE.1 _).filter _
  have ndS : S.Nodup := by
    rw [eqS]
    exact ((inside_nd vn _).filter _).filter _
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have ir : ∀ {x y}, B x y → x≠y :=
    fun h e => G.partite h.1 (congrArg Prod.fst e)
  have oldMem : ∀ {a b}, (a,b)∈H → B a b ∧ ¬ LowAt B a ∧ ¬LowAt B b := by
    intro a b h
    obtain ⟨e,hl⟩ := List.mem_filter.mp h
    change (!blockLowBit G A a && !blockLowBit G A b) = true at hl
    have e' : B a b := (induced_edges_complete exactE A _ _).mpr (Or.inl e)
    have ne : ¬LowAt B a ∧ ¬LowAt B b := by
      simp only [Bool.and_eq_true] at hl
      exact ⟨fun h => by simp [low_bit_true.mpr h] at hl,
        fun h => by simp [low_bit_true.mpr h] at hl⟩
    exact ⟨e',ne.1,ne.2⟩
  refine ⟨S,eqS,threadKeys_nodup ndH ndS ndD,?_,?_⟩
  · intro t h
    change t∈F at h
    rcases List.mem_append.mp h with hm|hm
    · rcases List.mem_append.mp hm with hm|hm
      · obtain ⟨p,pm,eq⟩ := List.mem_map.mp hm
        subst t
        obtain ⟨a,b⟩ := p
        obtain ⟨e,ha,hb⟩ := oldMem pm
        exact ⟨_,LocalThread.direct e (ir e) ha hb⟩
      · obtain ⟨z,zm,rfl⟩ := List.mem_map.mp hm
        have m : z∈lowList G A vs := by
          have v := zm
          rw [eqS] at v
          exact (List.mem_filter.mp v).1
        have l := (mem_low_list.mp m).2.2
        obtain ⟨a,b,ea,eb,ha,hb,ab⟩ := singleton_low_ends l (fun w e g => iso z zm w g e)
        exact ⟨_,LocalThread.singleton (sym ea) eb ab.1 l ha hb ab⟩
    · obtain ⟨p,pm,eq⟩ := List.mem_map.mp hm
      subst t
      obtain ⟨z,w⟩ := p
      obtain ⟨mem,za,wa,lz,lw⟩ := double_mem.mp pm
      have zw : B z w := ⟨(exactE.2.2 _ _).mpr (Or.inl mem),za,wa⟩
      obtain ⟨a,b,ea,eb,ab,ha,hb,dz,dw,shortcut⟩ := actual_low_pair_ends sat el bm
        (inside_nd vn _) (fun q qm => (inside_mem.mp qm).2) size zw lz lw
      exact ⟨_,LocalThread.double (sym ea) zw eb ab lz lw ha hb dz dw shortcut⟩
  · simpa [threadKeys,List.length_append,Nat.add_assoc] using rank

#print axioms actual_local_threads_exist
end LowerPath
end LongCyclePartite