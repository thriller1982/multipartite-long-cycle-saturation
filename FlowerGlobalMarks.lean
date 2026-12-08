import FlowerQShapes

namespace LongCyclePartite.FlowerBase

inductive GlobalMark (m : Nat) where
  | point : Fin (4*m) → GlobalMark m
  | edge : Fin (6*m) → GlobalMark m

def markCol {m : Nat} : GlobalMark m → Nat
  | .point x => x.val/4
  | .edge i => column i

theorem markCol_lt {m : Nat} (M : GlobalMark m) : markCol M<m := by
  cases M with
  | point x => have := x.isLt; change x.val/4<m; omega
  | edge i => exact col_lt i

def globalEnds {m : Nat} : GlobalMark m → List (Fin (4*m))
  | .point x => [x]
  | .edge i => [(endpointMap i).1,(endpointMap i).2]

def globalForbid {m : Nat} : GlobalMark m → List (Fin (4*m)×Fin (4*m))
  | .point _ => []
  | .edge i => [endpointMap i]

def globalWitness {m : Nat} (A B : GlobalMark m) (miss : Nat) : Prop :=
  ∃ x∈globalEnds A, ∃ y∈globalEnds B,
    longPath (fun u v => modelAdj m u v ∧ avoidPairs (globalForbid A++globalForbid B) u v) (4*m-miss) x y

structure InLocal {m h j : Nat} (hh : h<m) (hj : j+1<m) (A : GlobalMark m) (B : LocalMark) : Prop where
  ends : (globalEnds A).map (turn h hh)=localEnds hj B
  forbidden : mappedPairs (turn h hh) (globalForbid A)=localForbid hj B

theorem turn_global_point {m h j : Nat} (hh : h<m) (hj : j+1<m) (x : Fin (4*m))
    (d : turnedCol m h (x.val/4)=j) :
    ∃ v : Fin 4, InLocal hh hj (.point x) (.point v) := by
  let v : Fin 4 := ⟨turnedTip m h (x.val/4) (x.val%4),turned_tip_bound (Nat.mod_lt _ (by decide))⟩
  have eq : turn h hh x=cell j v.val (by omega : j<m) v.isLt :=
    coordinates_ext (by rw [turn_col,cell_col]; exact d) (by rw [turn_tip,cell_tip])
  exact ⟨v,by constructor <;> simp [globalEnds,globalForbid,localEnds,localForbid,mappedPairs,eq]⟩

theorem turn_global_edge {m h j : Nat} (hh : h<m) (hj : j+1<m) (i : Fin (6*m))
    (d : turnedCol m h (column i)=j) :
    ∃ e : Fin 6, InLocal hh hj (.edge i) (.edge e) := by
  obtain ⟨e,a,b⟩ := turn_edge_to_local hh i d hj
  refine ⟨e,?_⟩
  constructor
  · simp [globalEnds,localEnds,a,b]
  · simp [globalForbid,localForbid,mappedPairs,a,b]

theorem unturn_local_witness {m h j k : Nat} {hh : h<m} {hj : j+1<m} {hk : k+1<m}
    {A B : GlobalMark m} {a b : LocalMark} {miss : Nat}
    (al : InLocal hh hj A a) (bl : InLocal hh hk B b)
    (w : localWitness hj hk a b miss) : globalWitness A B miss := by
  obtain ⟨x,xe,y,ye,p,nd,c,hd,tl,len⟩ := w
  have xx : unturn h hh x∈globalEnds A := by
    rw [←al.ends] at xe
    obtain ⟨q,qm,eq⟩ := List.mem_map.mp xe
    rw [←eq,unturn_turn]
    exact qm
  have yy : unturn h hh y∈globalEnds B := by
    rw [←bl.ends] at ye
    obtain ⟨q,qm,eq⟩ := List.mem_map.mp ye
    rw [←eq,unturn_turn]
    exact qm
  have pp : (p.map (unturn h hh)).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp
    intro x y ne eq
    exact ne ((turn_unturn hh x).symm.trans ((congrArg (turn h hh) eq).trans (turn_unturn hh y)))
  have cc : ∀ {u v}, modelAdj m u v ∧ avoidPairs (localForbid hj a++localForbid hk b) u v →
      modelAdj m (unturn h hh u) (unturn h hh v) ∧
        avoidPairs (globalForbid A++globalForbid B) (unturn h hh u) (unturn h hh v) := by
    intro u v e
    refine ⟨unturn_adj hh e.1,?_⟩
    intro z zm ev
    have mapped : (turn h hh z.1,turn h hh z.2)∈localForbid hj a++localForbid hk b := by
      rw [←al.forbidden,←bl.forbidden]
      unfold mappedPairs
      rw [←List.map_append]
      exact List.mem_map_of_mem _ zm
    apply e.2 _ mapped
    have applyEq {w q : Fin (4*m)} (t : unturn h hh w=q) : w=turn h hh q :=
      (turn_unturn hh w).symm.trans (congrArg (turn h hh) t)
    rcases ev with ⟨w,z⟩|⟨w,z⟩
    · exact Or.inl ⟨applyEq w,applyEq z⟩
    · exact Or.inr ⟨applyEq w,applyEq z⟩
  exact ⟨_,xx,_,yy,p.map (unturn h hh),pp,chain_map (unturn h hh) cc _ c,
    by simp [List.head?_map,hd],by simp [List.getLast?_map,tl],by simpa using len⟩

theorem global_witness_swap {m miss : Nat} {A B : GlobalMark m} (g : globalWitness A B miss) :
    globalWitness B A miss := by
  obtain ⟨x,xm,y,ym,p,pn,c,h,t,l⟩ := g
  have rr : longPath (fun u v => modelAdj m u v ∧ avoidPairs (globalForbid B++globalForbid A) u v)
      (4*m-miss) x y := by
    refine ⟨p,pn,chain_mono (fun ev => ⟨ev.1,fun e em => ev.2 e (List.mem_append.mpr (List.mem_append.mp em).symm)⟩) _ c,h,t,l⟩
  exact ⟨y,ym,x,xm,marked_path_reverse rr⟩

theorem global_points_incident {m h j k : Nat} {hh : h<m} {hj : j+1<m} {hk : k+1<m}
    {x : Fin (4*m)} {i : Fin (6*m)} {v : Fin 4} {e : Fin 6}
    (xN : InLocal hh hj (.point x) (.point v)) (iN : InLocal hh hk (.edge i) (.edge e)) :
    x∈globalEnds (.edge i) ↔ touches j k v e := by
  have xEq : turn h hh x=cell j v.val (by omega : j<m) v.isLt := by
    have z := xN.ends
    change [turn h hh x]=[cell j v.val (by omega : j<m) v.isLt] at z
    simpa using z
  have g : x∈globalEnds (.edge i) ↔ turn h hh x∈localEnds hk (.edge e) := by
    rw [←iN.ends]
    exact ⟨List.mem_map_of_mem _,fun xm => by
      obtain ⟨y,ym,eq⟩ := List.mem_map.mp xm
      exact turn_inj hh eq ▸ ym⟩
  rw [g,xEq,local_point_mem_edge]

#print axioms unturn_local_witness
#print axioms global_points_incident
end LongCyclePartite.FlowerBase
