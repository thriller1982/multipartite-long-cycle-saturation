import LowerResidueTwoGraphAllocation

namespace LongCyclePartite
namespace LowerPath

def ThreadKey.inner {V : Type} : ThreadKey V → List V
  | .direct _ => []
  | .singleton z => [z]
  | .double (z,w) => [z,w]

theorem ThreadKey.inner_small {V : Type} (t : ThreadKey V) : t.inner.length≤2 := by
  cases t <;> simp [ThreadKey.inner]

theorem thread_inner_closed {V : Type} {R : V→V→Prop}
    {t : ThreadKey V} {f : ThreadEnds V} (ok : LocalThread R t f)
    {z w : V} (zm : z∈t.inner) (zw : R z w) :
    w=f.a ∨ w=f.b ∨ w∈t.inner := by
  cases ok with
  | direct => simp [ThreadKey.inner] at zm
  | @singleton a b v _ _ _ _ _ _ nb =>
    simp [ThreadKey.inner] at zm
    subst z
    rcases nb.2 w zw with e|e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  | @double a b v u _ _ _ _ _ _ _ _ nv nu _ =>
    simp [ThreadKey.inner] at zm
    rcases zm with e|e <;> subst z
    · rcases nv.2 w zw with e|e
      · exact Or.inl e
      · exact Or.inr (Or.inr (by simp [ThreadKey.inner,e]))
    · rcases nu.2 w zw with e|e
      · exact Or.inr (Or.inr (by simp [ThreadKey.inner,e]))
      · exact Or.inr (Or.inl e)

theorem thread_inner_low {V : Type} {R : V→V→Prop}
    {t : ThreadKey V} {f : ThreadEnds V} (ok : LocalThread R t f) :
    ∀ z∈t.inner, LowAt R z := by
  cases ok with
  | direct => simp [ThreadKey.inner]
  | @singleton a b v _ _ _ lv _ _ _ => simpa [ThreadKey.inner] using lv
  | @double a b v u _ _ _ _ lv lu _ _ _ _ _ =>
    intro z zm
    simp [ThreadKey.inner] at zm
    rcases zm with eq|eq
    · exact eq.symm ▸ lv
    · exact eq.symm ▸ lu

theorem thread_inner_chain {V : Type} {R : V→V→Prop}
    (sym : ∀ {a b}, R a b → R b a) (ir : ∀ {a b}, R a b → a≠b)
    {t : ThreadKey V} {f : ThreadEnds V} (ok : LocalThread R t f)
    {a b : V} (ends : EdgeEq a b f.pair) :
    ∃ p : List V, p.Nodup ∧ a∉p ∧ b∉p ∧ chain R (a::(p++[b])) ∧
      (∀ z∈p,z∈t.inner) := by
  obtain ⟨r,strong,ha,hb,walk,sub⟩ :
      ∃ r : List V, r.Nodup ∧ f.a∉r ∧ f.b∉r ∧ chain R (f.a::(r++[f.b])) ∧
        (∀ z∈r,z∈t.inner) := by
    cases ok with
    | direct e _ _ _ =>
      exact ⟨[],by simp,by simp,by simp,⟨e,trivial⟩,by simp⟩
    | @singleton a b z e g _ l h1 h2 _ =>
      exact ⟨[z],by simp,by simpa using ir e,by simpa using (ir g).symm,
        ⟨e,g,trivial⟩,by simp [ThreadKey.inner]⟩
    | @double a b z w e g h _ l1 l2 h1 h2 _ _ _ =>
      have az : a≠z := ir e
      have aw : a≠w := fun q => h1 (q.symm ▸ l2)
      have bz : b≠z := fun q => h2 (q.symm ▸ l1)
      have bw : b≠w := (ir h).symm
      exact ⟨[z,w],by simp [ir g],by simp [az,aw],by simp [bz,bw],
        ⟨e,g,h,trivial⟩,by simp [ThreadKey.inner]⟩
  rcases ends with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · change a=f.a at ha'
    change b=f.b at hb'
    rw [ha',hb']
    exact ⟨r,strong,ha,hb,walk,sub⟩
  · change a=f.b at ha'
    change b=f.a at hb'
    rw [ha',hb']
    have c := chain_reverse sym _ walk
    refine ⟨r.reverse,List.pairwise_reverse.mpr (strong.imp Ne.symm),
      by simpa using hb,by simpa using ha,?_,?_⟩
    · simpa [List.reverse_cons,List.reverse_append,List.append_assoc] using c
    · intro z zm
      exact sub z (List.mem_reverse.mp zm)

theorem thread_incident_member {V : Type} {R : V→V→Prop}
    {t : ThreadKey V} {f : ThreadEnds V} (ok : LocalThread R t f)
    {x y : V} (it : incidentTo x y f) :
    y=f.a ∨ y=f.b ∨ y∈t.inner := by
  cases ok with
  | direct =>
    exact it.elim (fun h => Or.inr (Or.inl h.2)) (fun h => Or.inl h.2)
  | singleton =>
    exact Or.inr (Or.inr (by simpa [ThreadKey.inner,incidentTo] using it.elim And.right And.right))
  | double =>
    exact Or.inr (Or.inr (by
      have hh := it.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
      simpa [ThreadKey.inner] using hh))

private theorem double_flat_bound {J V : Type} (L : List J) (f : J→List V)
    (small : ∀ x∈L, (f x).length≤2) :
    (L.flatMap f).length≤2*L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have p := small a (by simp)
    have q := ih (fun x m => small x (List.mem_cons_of_mem _ m))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem two_mark_bounds {T : Type} (L : List T) (p q : T→Bool) :
    (L.filter (fun t => p t || q t)).length+
    (L.filter (fun t => p t && q t)).length=
    (L.filter p).length+(L.filter q).length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> cases g : q a <;> simp [h,g] <;> omega

namespace Skeleton

variable {k n : Nat} {G : HostSubgraph k n} {A : CoreV k n→Prop}
    {vs : List (CoreV k n)} {es : List (CoreV k n×CoreV k n)}
abbrev Whole (Q : Skeleton G A vs es) := Q.simple++Q.extra
def touches (Q : Skeleton G A vs es) (x : CoreV k n) (t : ThreadKey (CoreV k n)) : Bool :=
  x==(endsKey (Q.get t)).1 || x==(endsKey (Q.get t)).2

theorem touches_iff (Q : Skeleton G A vs es) (x : CoreV k n) (t : ThreadKey (CoreV k n)) :
    Q.touches x t = true ↔ x=(Q.get t).a ∨ x=(Q.get t).b := by
  rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩ <;>
    simp only [touches,Bool.or_eq_true,beq_iff_eq,a,b,or_comm]

theorem whole_sound (Q : Skeleton G A vs es) {t} (m : t∈Q.Whole) :
    LocalThread (Induced G.adj A) t (Q.get t) :=
  Q.sound t ((List.mem_append.mp m).elim (Q.simpleSub t) (Q.extraSub t))

theorem whole_mark_count (Q : Skeleton G A vs es) (x : CoreV k n) :
    (Q.Whole.filter (Q.touches x)).length =
      degreeAt Q.simpleEdges x+degreeAt Q.extraEdges x := by
  let sig := endsKey ∘ Q.get
  have irr {t} (m : t∈Q.Whole) : (sig t).1≠(sig t).2 := by
    have h := localThread_distinct (Q.whole_sound m)
    rcases endsKey_ends (Q.get t) with ⟨a,b⟩|⟨a,b⟩
    · exact fun e => h (a.trans (e.trans b.symm))
    · exact fun e => h (a.trans (e.symm.trans b.symm))
  rw [Skeleton.simpleEdges,Skeleton.extraEdges]
  rw [degreeAt_filter_edges Q.simple sig x (fun _ m => irr (List.mem_append.mpr (Or.inl m))),
      degreeAt_filter_edges Q.extra sig x (fun _ m => irr (List.mem_append.mpr (Or.inr m)))]
  simp only [Whole,List.filter_append,List.length_append]
  rfl

theorem corridor_bounds (Q : Skeleton G A vs es) {x y : CoreV k n}
    (x4 : degreeAt Q.simpleEdges x+degreeAt Q.extraEdges x≤4)
    (y4 : degreeAt Q.simpleEdges y+degreeAt Q.extraEdges y≤4)
    (common : 2≤(Q.Whole.filter (fun t => Q.touches x t && Q.touches y t)).length) :
    ((Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)).flatMap ThreadKey.inner).length≤12 := by
  have c := two_mark_bounds Q.Whole (Q.touches x) (Q.touches y)
  rw [Q.whole_mark_count,Q.whole_mark_count] at c
  have q := double_flat_bound (Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)) ThreadKey.inner (fun t _ => t.inner_small)
  omega

theorem select_mem {L : List (ThreadKey (CoreV k n))} {t}
    (m : t∈L) {z : CoreV k n} (h : z∈t.inner) :
    z∈L.flatMap ThreadKey.inner := List.mem_flatMap.mpr ⟨t,m,h⟩

theorem whole_near_closed (Q : Skeleton G A vs es)
    {L : List (ThreadKey (CoreV k n))} {old : List (CoreV k n)}
    (sub : ∀ t∈L,t∈Q.Whole)
    (oldEnds : ∀ t∈L,(Q.get t).a∈old ∧ (Q.get t).b∈old)
    {z w : CoreV k n} (zm : z∈L.flatMap ThreadKey.inner) (zw : Induced G.adj A z w) :
    w∈old++L.flatMap ThreadKey.inner := by
  obtain ⟨t,tm,zt⟩ := List.mem_flatMap.mp zm
  have near := thread_inner_closed (Q.whole_sound (sub t tm)) zt zw
  obtain ⟨aa,bb⟩ := oldEnds t tm
  apply List.mem_append.mpr
  rcases near with e|e|it
  · exact Or.inl (e.symm ▸ aa)
  · exact Or.inl (e.symm ▸ bb)
  · exact Or.inr (select_mem tm it)

theorem whole_at_ports (Q : Skeleton G A vs es)
    {x y : CoreV k n} {old : List (CoreV k n)}
    (portsX : ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x t → t∈old)
    (portsY : ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) y t → t∈old)
    (xo : x∈old) (yo : y∈old)
    {t} (tm : t∈Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)) :
    (Q.get t).a∈old ∧ (Q.get t).b∈old := by
  have sym : ∀ {a b}, Induced G.adj A a b → Induced G.adj A b a :=
    fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  obtain ⟨inW,tx⟩ := List.mem_filter.mp tm
  have c := localThread_contract (Q.whole_sound inW)
  rw [Bool.or_eq_true] at tx
  rcases tx with t1|t2
  · rcases (Q.touches_iff x t).mp t1 with h|h
    · exact ⟨h ▸ xo,by rw [←h] at c; exact portsX _ c⟩
    · exact ⟨by have r := contract_symm @sym c; rw [←h] at r; exact portsX _ r,h ▸ xo⟩
  · rcases (Q.touches_iff y t).mp t2 with h|h
    · exact ⟨h ▸ yo,by rw [←h] at c; exact portsY _ c⟩
    · exact ⟨by have r := contract_symm @sym c; rw [←h] at r; exact portsY _ r,h ▸ yo⟩

theorem selected_raw_neighbor (Q : Skeleton G A vs es)
    {x y z w : CoreV k n} {old : List (CoreV k n)}
    (zHigh : ¬LowAt (Induced G.adj A) z)
    (ports : ∀ t∈Q.Whole.filter (fun t => Q.touches x t || Q.touches y t),
      (Q.get t).a∈old ∧ (Q.get t).b∈old)
    (focus : z=x ∨ z=y) (zw : Induced G.adj A z w) :
    w∈old++((Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)).flatMap ThreadKey.inner) := by
  obtain ⟨t,tm,it⟩ := Q.rawCover z zHigh w zw
  have memW : t∈Q.Whole := List.mem_append.mpr (Q.partition _ tm)
  have mark : Q.touches z t=true := (Q.touches_iff _ _).mpr
      (it.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have memS : t∈Q.Whole.filter (fun t => Q.touches x t || Q.touches y t) := by
    apply List.mem_filter.mpr
    refine ⟨memW,?_⟩
    rw [Bool.or_eq_true]
    rcases focus with rfl|rfl
    · exact Or.inl mark
    · exact Or.inr mark
  have ends := ports t memS
  have m := thread_incident_member (Q.sound t tm) it
  apply List.mem_append.mpr
  rcases m with a|b|i
  · exact Or.inl (a.symm ▸ ends.1)
  · exact Or.inl (b.symm ▸ ends.2)
  · exact Or.inr (select_mem memS i)

theorem corridor_sealed (Q : Skeleton G A vs es)
    {a b x y : CoreV k n} {old : List (CoreV k n)}
    (casesOld : ∀ z∈old,z=a ∨ z=b ∨ z=x ∨ z=y)
    (xHigh : ¬LowAt (Induced G.adj A) x) (yHigh : ¬LowAt (Induced G.adj A) y)
    (portsX : ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x t → t∈old)
    (portsY : ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) y t → t∈old)
    (xo : x∈old) (yo : y∈old)
    {z w : CoreV k n}
    (zw : Induced G.adj A z w)
    (zm : z∈old++((Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)).flatMap ThreadKey.inner))
    (wm : w∉old++((Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)).flatMap ThreadKey.inner)) :
    z=a ∨ z=b := by
  have ports := fun t (m : t∈Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)) =>
    Q.whole_at_ports portsX portsY xo yo m
  rcases List.mem_append.mp zm with sz|sz
  · rcases casesOld z sz with e|e|e|e
    · exact Or.inl e
    · exact Or.inr e
    · exact False.elim (wm (Q.selected_raw_neighbor (e.symm ▸ xHigh) (fun t m => ports t m) (Or.inl e) zw))
    · exact False.elim (wm (Q.selected_raw_neighbor (e.symm ▸ yHigh) (fun t m => ports t m) (Or.inr e) zw))
  · exact False.elim (wm (Q.whole_near_closed (L:=Q.Whole.filter (fun t => Q.touches x t || Q.touches y t)) (fun _ m => (List.mem_filter.mp m).1) (fun t m => ports t m) sz zw))

theorem thread_for_contract (Q : Skeleton G A vs es) {x y : CoreV k n}
    (c : Contract (Induced G.adj A) (LowAt (Induced G.adj A)) x y) :
    ∃ t∈Q.Whole, EdgeEq x y (Q.get t).pair := by
  have helper {a b : CoreV k n} (h : (a,b)∈Q.simpleEdges) :
      ∃ t∈Q.Whole, EdgeEq a b (Q.get t).pair := by
    obtain ⟨t,tm,eq⟩ := List.mem_map.mp h
    have e1 : (endsKey (Q.get t)).1=a := congrArg Prod.fst eq
    have e2 : (endsKey (Q.get t)).2=b := congrArg Prod.snd eq
    refine ⟨t,List.mem_append.mpr (Or.inl tm),?_⟩
    rcases endsKey_ends (Q.get t) with ⟨p,q⟩|⟨p,q⟩
    · exact Or.inl ⟨e1.symm.trans p.symm,e2.symm.trans q.symm⟩
    · exact Or.inr ⟨e1.symm.trans q.symm,e2.symm.trans p.symm⟩
  rcases (Q.simpleAdj _ _).mp c with f|r
  · exact helper f
  · obtain ⟨t,tm,aa|bb⟩ := helper r
    · exact ⟨t,tm,Or.inr ⟨aa.2,aa.1⟩⟩
    · exact ⟨t,tm,Or.inl ⟨bb.2,bb.1⟩⟩

theorem eq_touches (Q : Skeleton G A vs es) {t : ThreadKey (CoreV k n)} {a b : CoreV k n}
    (e : EdgeEq a b (Q.get t).pair) : Q.touches a t=true ∧ Q.touches b t=true := by
  rcases e with r|r
  · exact ⟨(Q.touches_iff _ _).mpr (Or.inl r.1),(Q.touches_iff _ _).mpr (Or.inr r.2)⟩
  · exact ⟨(Q.touches_iff _ _).mpr (Or.inr r.1),(Q.touches_iff _ _).mpr (Or.inl r.2)⟩

theorem double_direct_common (Q : Skeleton G A vs es) {e : CoreV k n×CoreV k n}
    (em : e∈doubleEdges G A es) {a b : CoreV k n}
    (ends : EdgeEq a b (Q.get (.double e)).pair) :
    2≤(Q.Whole.filter (fun t => Q.touches a t && Q.touches b t)).length := by
  let L := Q.Whole.filter (fun t => Q.touches a t && Q.touches b t)
  have dm : ThreadKey.double e∈Q.Whole :=
    List.mem_append.mpr (Or.inr (Q.doubleIn e.1 e.2 em))
  have cover : ∀ x, ¬LowAt (Induced G.adj A) x → ∀ y, Induced G.adj A x y →
      ∃ t∈Q.Whole, incidentTo x y (Q.get t) := by
    intro x xh y xy
    obtain ⟨t,tm,inc⟩ := Q.rawCover x xh y xy
    exact ⟨t,List.mem_append.mpr (Q.partition t tm),inc⟩
  obtain ⟨t,tm,form,ends2⟩ :=
    direct_visible_for_double (F:=Q.Whole) (get:=Q.get) (fun _ m => Q.whole_sound m) cover dm
  have other : EdgeEq a b (Q.get t).pair := by
    rcases ends with ⟨a0,b0⟩|⟨a0,b0⟩ <;> rcases ends2 with ⟨e0,e1⟩|⟨e0,e1⟩
    · exact Or.inl ⟨a0.trans e0,b0.trans e1⟩
    · exact Or.inr ⟨a0.trans e0,b0.trans e1⟩
    · exact Or.inr ⟨a0.trans e1,b0.trans e0⟩
    · exact Or.inl ⟨a0.trans e1,b0.trans e0⟩
  have dm' : ThreadKey.double e∈L :=
    List.mem_filter.mpr ⟨dm,by simp [(Q.eq_touches ends).1,(Q.eq_touches ends).2]⟩
  have tm' : t∈L :=
    List.mem_filter.mpr ⟨tm,by simp [(Q.eq_touches other).1,(Q.eq_touches other).2]⟩
  have ne : t≠ThreadKey.double e := by rcases form with rfl|rfl <;> intro h <;> cases h
  change 2≤L.length
  cases eq : L with
  | nil => rw [eq] at tm'; cases tm'
  | cons v r =>
    cases r with
    | nil =>
      rw [eq] at dm' tm'
      exact False.elim (ne ((List.mem_singleton.mp tm').trans (List.mem_singleton.mp dm').symm))
    | cons v r => simp

theorem two_hop_corridor_color (Q : Skeleton G A vs es) {ell : Nat}
    (sat : saturated G ell) (ellMin : 18≤ell) (bm : MaximalRobust G.adj A)
    {a u v : CoreV k n}
    (au : Contract (Induced G.adj A) (LowAt (Induced G.adj A)) a u)
    (uv : Induced G.adj A u v) (vh : ¬LowAt (Induced G.adj A) v)
    (u4 : degreeAt Q.simpleEdges u+degreeAt Q.extraEdges u≤4)
    (ports : ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) u t → t=a ∨ t=v)
    (noseam : ¬G.adj a v) : a.1=v.1 := by
  let B := Induced G.adj A
  let L := Q.Whole.filter (fun t => Q.touches u t || Q.touches u t)
  let old := [a,u,v]
  let W := old++L.flatMap ThreadKey.inner
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have ir : ∀ {x y}, B x y → x≠y :=
    fun e h => G.partite e.1 (congrArg Prod.fst h)
  obtain ⟨t,tm,et⟩ := Q.thread_for_contract au
  have aA : A a := by
    have q := localThread_near @sym (Q.whole_sound tm)
    rcases et with ⟨h,_⟩|⟨h,_⟩
    · exact h.symm ▸ q.1.2.1
    · exact h.symm ▸ q.2.2.1
  obtain ⟨p,pnd,pna,pnu,pc,pm⟩ := thread_inner_chain @sym @ir (Q.whole_sound tm) et
  have noV : v∉p := fun m => vh (thread_inner_low (Q.whole_sound tm) v (pm v m))
  have long : chain B (a::((p++[u])++[v])) :=
    by
      have last : (a::(p++[u])).getLast?=some u := by
        exact List.getLast?_eq_some_iff.mpr ⟨a::p,rfl⟩
      exact chain_append_one pc last uv
  have mL : t∈L := List.mem_filter.mpr ⟨tm,by simp [(Q.eq_touches et).2]⟩
  have inside : ∀ z∈p++[u],z∈W := by
    intro z m
    rcases List.mem_append.mp m with h|h
    · exact List.mem_append.mpr (Or.inr (select_mem mL (pm z h)))
    · exact List.mem_append.mpr (Or.inl (by simp [old,List.mem_singleton.mp h]))
  have small : W.length<ell := by
    have z : L.length≤4 := by
      have z := Q.whole_mark_count u
      have ee : (fun t => Q.touches u t || Q.touches u t) = Q.touches u := by
        funext t
        simp
      change (Q.Whole.filter (fun t => Q.touches u t || Q.touches u t)).length≤4
      rw [ee,z]
      exact u4
    have step := double_flat_bound L ThreadKey.inner (fun j _ => j.inner_small)
    simp only [W,List.length_append]
    change 3+(L.flatMap ThreadKey.inner).length<ell
    omega
  have port : ∀ t, Contract B (LowAt B) u t → t∈old := by
    intro t e
    rcases ports t e with rfl|rfl <;> simp [old]
  exact two_port_missing_same_part sat bm aA uv.2.2 (I:=W) (r:=p++[u])
    (by simp [W,old]) (by simp [W,old]) (by
      intro z w e zm wm
      exact Q.corridor_sealed (x:=u) (y:=u) (old:=old)
        (by intro z h; simp [old] at h; rcases h with rfl|rfl|rfl <;> simp)
        au.2.1 au.2.1 port port (by simp [old]) (by simp [old]) e zm wm)
    (Alternating.nodup_add_last p u pnu pnd) (by simp [pna,au.2.2.1])
    (by simp [noV,ir uv,(ir uv).symm]) long inside (by omega) small noseam

theorem three_hop_corridor_color (Q : Skeleton G A vs es) {ell : Nat}
    (sat : saturated G ell) (ellMin : 18≤ell) (bm : MaximalRobust G.adj A)
    {a u v w : CoreV k n}
    (au : Contract (Induced G.adj A) (LowAt (Induced G.adj A)) a u)
    (uv : Induced G.adj A u v) (vw : Induced G.adj A v w)
    (vh : ¬LowAt (Induced G.adj A) v) (wh : ¬LowAt (Induced G.adj A) w)
    (uw : u≠w) (av : a≠v)
    (common : 2≤(Q.Whole.filter (fun t => Q.touches u t && Q.touches v t)).length)
    (u4 : degreeAt Q.simpleEdges u+degreeAt Q.extraEdges u≤4)
    (v4 : degreeAt Q.simpleEdges v+degreeAt Q.extraEdges v≤4)
    (portsV : ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) v t → t=u ∨ t=w)
    (ports : ∀ t, Contract (Induced G.adj A) (LowAt (Induced G.adj A)) u t → t=a ∨ t=v)
    (noseam : ¬G.adj a w) : a.1=w.1 := by
  let B := Induced G.adj A
  let L := Q.Whole.filter (fun t => Q.touches u t || Q.touches v t)
  let old := [a,u,v,w]
  let W := old++L.flatMap ThreadKey.inner
  have sym : ∀ {x y}, B x y → B y x := fun h => ⟨G.symmetric h.1,h.2.2,h.2.1⟩
  have ir : ∀ {x y}, B x y → x≠y :=
    fun e h => G.partite e.1 (congrArg Prod.fst h)
  obtain ⟨t,tm,et⟩ := Q.thread_for_contract au
  have aA : A a := by
    have q := localThread_near @sym (Q.whole_sound tm)
    rcases et with ⟨h,_⟩|⟨h,_⟩
    · exact h.symm ▸ q.1.2.1
    · exact h.symm ▸ q.2.2.1
  obtain ⟨p,pnd,pna,pnu,pc,pm⟩ := thread_inner_chain @sym @ir (Q.whole_sound tm) et
  have noV : v∉p := fun m => vh (thread_inner_low (Q.whole_sound tm) v (pm v m))
  have noW : w∉p := fun m => wh (thread_inner_low (Q.whole_sound tm) w (pm w m))
  have mid : chain B (a::((p++[u])++[v])) :=
    by
      have last : (a::(p++[u])).getLast?=some u := by
        exact List.getLast?_eq_some_iff.mpr ⟨a::p,rfl⟩
      exact chain_append_one pc last uv
  have last : (a::((p++[u])++[v])).getLast?=some v :=
    List.getLast?_eq_some_iff.mpr ⟨a::(p++[u]),rfl⟩
  have long : chain B (a::(((p++[u])++[v])++[w])) := chain_append_one mid last vw
  have mL : t∈L := List.mem_filter.mpr ⟨tm,by simp [(Q.eq_touches et).2]⟩
  have inside : ∀ z∈(p++[u])++[v],z∈W := by
    intro z m
    rcases List.mem_append.mp m with h|h
    · rcases List.mem_append.mp h with t|t
      · exact List.mem_append.mpr (Or.inr (select_mem mL (pm z t)))
      · exact List.mem_append.mpr (Or.inl (by simp [old,List.mem_singleton.mp t]))
    · exact List.mem_append.mpr (Or.inl (by simp [old,List.mem_singleton.mp h]))
  have small : W.length<ell := by
    have z := Q.corridor_bounds u4 v4 common
    simp only [W,List.length_append]
    change 4+(L.flatMap ThreadKey.inner).length<ell
    change (L.flatMap ThreadKey.inner).length≤12 at z
    omega
  have port : ∀ t, Contract B (LowAt B) u t → t∈old := by
    intro t e
    rcases ports t e with rfl|rfl <;> simp [old]
  have portV : ∀ t, Contract B (LowAt B) v t → t∈old := by
    intro t e
    rcases portsV t e with rfl|rfl <;> simp [old]
  exact two_port_missing_same_part sat bm aA vw.2.2 (I:=W) (r:=(p++[u])++[v])
    (by simp [W,old]) (by simp [W,old]) (by
      intro z w e zm wm
      exact Q.corridor_sealed (x:=u) (y:=v) (old:=old)
        (by intro z h; simp [old] at h; rcases h with rfl|rfl|rfl|rfl <;> simp)
        au.2.1 vh port portV (by simp [old]) (by simp [old]) e zm wm)
    (Alternating.nodup_add_last (p++[u]) v
      (by simp [noV,(ir uv).symm]) (Alternating.nodup_add_last p u pnu pnd))
    (by simp [pna,au.2.2.1,av]) (by simp [noW,uw.symm,(ir vw).symm]) long inside (by omega) small noseam

end Skeleton

#print axioms thread_inner_closed
#print axioms thread_inner_chain
#print axioms Skeleton.whole_mark_count
#print axioms Skeleton.corridor_bounds
#print axioms Skeleton.corridor_sealed
#print axioms Skeleton.double_direct_common
#print axioms Skeleton.two_hop_corridor_color
#print axioms Skeleton.three_hop_corridor_color
end LowerPath
end LongCyclePartite
