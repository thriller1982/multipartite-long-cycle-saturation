import FlowerBoundedPath

namespace LongCyclePartite.FlowerBase
open LowerPath (EdgeEq chain_splice_at)

namespace InsertPath

variable {V W : Type}

def steps : List V → List (V×V)
  | a::b::t => (a,b)::steps (b::t)
  | _ => []

def expand (f : V→W) (inside : V→V→List W) : List V → List W
  | [] => []
  | [x] => [f x]
  | x::y::t => f x::(inside x y++expand f inside (y::t))

def inserted (inside : V→V→List W) : List V → Nat
  | a::b::t => (inside a b).length+inserted inside (b::t)
  | _ => 0

theorem steps_endpoints {l : List V} {e : V×V} (h : e∈steps l) : e.1∈l ∧ e.2∈l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    cases t with
    | nil => cases h
    | cons b t =>
      rcases List.mem_cons.mp h with rfl|tm
      · exact ⟨by simp,by simp⟩
      · exact ⟨List.mem_cons_of_mem _ (ih tm).1,List.mem_cons_of_mem _ (ih tm).2⟩

theorem steps_chain {R : V→V→Prop} {l : List V} {e : V×V}
    (c : chain R l) (h : e∈steps l) : R e.1 e.2 := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    cases t with
    | nil => cases h
    | cons b t =>
      rcases List.mem_cons.mp h with rfl|tm
      · exact c.1
      · exact ih c.2 tm

theorem first_cons (f : V→W) (mid : V→V→List W) (x : V) (q : List V) :
    ∃ r, expand f mid (x::q)=f x::r := by
  cases q with
  | nil => exact ⟨[],rfl⟩
  | cons y q => exact ⟨mid x y++expand f mid (y::q),rfl⟩

theorem expanded_length (f : V→W) (mid : V→V→List W) (l : List V) :
    (expand f mid l).length=l.length+inserted mid l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [expand,inserted,List.length_cons,List.length_append] at ih ⊢
      omega

theorem expanded_origin (f : V→W) (mid : V→V→List W) {l : List V} {x : W}
    (m : x∈expand f mid l) :
    (∃ z∈l, x=f z) ∨ ∃ e∈steps l, x∈mid e.1 e.2 := by
  induction l with
  | nil => cases m
  | cons a t ih =>
    cases t with
    | nil => exact Or.inl ⟨a,by simp,List.mem_singleton.mp m⟩
    | cons b t =>
      rcases List.mem_cons.mp m with h|m
      · exact Or.inl ⟨a,by simp,h⟩
      · rcases List.mem_append.mp m with lm|rm
        · exact Or.inr ⟨(a,b),by simp [steps],lm⟩
        · rcases ih rm with ⟨z,zm,e⟩|⟨ed,edm,rr⟩
          · exact Or.inl ⟨z,List.mem_cons_of_mem _ zm,e⟩
          · exact Or.inr ⟨ed,List.mem_cons_of_mem _ edm,rr⟩

theorem expanded_endpoints (f : V→W) (mid : V→V→List W) {l : List V} {x y : V}
    (h : l.head?=some x) (t : l.getLast?=some y) :
    (expand f mid l).head?=some (f x) ∧ (expand f mid l).getLast?=some (f y) := by
  induction l generalizing x y with
  | nil => cases h
  | cons a q ih =>
    have e : a=x := Option.some.inj h
    subst a
    cases q with
    | nil =>
      have e : x=y := Option.some.inj t
      subst y
      exact ⟨rfl,rfl⟩
    | cons b q =>
      have et : (b::q).getLast?=some y := by simpa using t
      have hh := (ih rfl et).2
      refine ⟨rfl,?_⟩
      change ((f x::mid x b)++expand f mid (b::q)).getLast?=some (f y)
      rw [List.getLast?_append,hh]
      rfl

theorem expanded_chain {R : V→V→Prop} {S : W→W→Prop}
    (f : V→W) (mid : V→V→List W)
    (walk : ∀ {a b}, R a b → chain S (f a::(mid a b++[f b])))
    {l : List V} (c : chain R l) : chain S (expand f mid l) := by
  induction l with
  | nil => trivial
  | cons a r ih =>
    cases r with
    | nil => trivial
    | cons b r =>
      obtain ⟨tail,e⟩ := first_cons f mid b r
      change chain S (f a::(mid a b++expand f mid (b::r)))
      rw [e]
      have m := ih c.2
      rw [e] at m
      exact chain_splice_at (l:=f a::mid a b) (walk c.1) m

theorem expanded_nodup {R : V→V→Prop} (f : V→W) (mid : V→V→List W)
    (inj : ∀ {x y}, f x=f y → x=y)
    (allNd : ∀ {x y}, R x y → (mid x y).Nodup)
    (away : ∀ {x y}, R x y → ∀ z, f z∉mid x y)
    (separate : ∀ {x y a b}, R x y → R a b →
      ¬((x=a ∧ y=b) ∨ (x=b ∧ y=a)) → ∀ w∈mid x y, w∉mid a b)
    {l : List V} (nd : l.Nodup) (chainL : chain R l) : (expand f mid l).Nodup := by
  induction l with
  | nil => simp [expand]
  | cons a t ih =>
    cases t with
    | nil => simp [expand]
    | cons b t =>
      obtain ⟨no,nt⟩ := List.nodup_cons.mp nd
      have tail := ih nt chainL.2
      have old : f a∉expand f mid (b::t) := by
        intro q
        rcases expanded_origin f mid q with ⟨z,zm,eq⟩|⟨e,em,wm⟩
        · exact no ((inj eq).symm ▸ zm)
        · exact away (steps_chain chainL.2 em) a wm
      have adj := chainL.1
      have disj : ∀ x∈mid a b, ∀ y∈expand f mid (b::t), x≠y := by
        intro x xm y ym e
        subst y
        rcases expanded_origin f mid ym with ⟨z,_,e⟩|⟨u,um,mm⟩
        · exact away adj z (e ▸ xm)
        · have ends := steps_endpoints um
          have ne : ¬((a=u.1 ∧ b=u.2) ∨ (a=u.2 ∧ b=u.1)) := by
            intro eq
            rcases eq with ⟨e,_⟩|⟨e,_⟩
            · exact no (e.symm ▸ ends.1)
            · exact no (e.symm ▸ ends.2)
          exact separate adj (steps_chain chainL.2 um) ne x xm mm
      exact List.nodup_cons.mpr ⟨fun m =>
        (List.mem_append.mp m).elim (fun h => away adj a h) old,
        EdgeLists.append_nd (allNd adj) tail disj⟩

theorem expand_valid_path {R : V→V→Prop} {S : W→W→Prop}
    (f : V→W) (mid : V→V→List W)
    (inj : ∀ {x y}, f x=f y → x=y)
    (allNd : ∀ {x y}, R x y → (mid x y).Nodup)
    (away : ∀ {x y}, R x y → ∀ z, f z∉mid x y)
    (separate : ∀ {x y a b}, R x y → R a b →
      ¬((x=a ∧ y=b) ∨ (x=b ∧ y=a)) → ∀ w∈mid x y, w∉mid a b)
    (walk : ∀ {a b}, R a b → chain S (f a::(mid a b++[f b])))
    {l : List V} {x y : V} (nd : l.Nodup) (ch : chain R l)
    (h : l.head?=some x) (t : l.getLast?=some y) :
    longPath S (l.length+inserted mid l) (f x) (f y) := by
  have ends := expanded_endpoints f mid h t
  exact ⟨expand f mid l,expanded_nodup f mid @inj @allNd @away @separate nd ch,
    expanded_chain f mid @walk ch,ends.1,ends.2,Nat.le_of_eq (expanded_length f mid l).symm⟩

#print axioms expand_valid_path
end InsertPath
end LongCyclePartite.FlowerBase