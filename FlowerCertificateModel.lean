import FlowerPumpGadgets
namespace LongCyclePartite
namespace FlowerCertificates

structure Row where
  middle : Nat
  tail : Nat
  route : List Nat

def pairKey (R : Row) : Nat × Nat := (R.middle, R.tail)

def mOf (same : Bool) (R : Row) : Nat :=
  (if same then 2 else 3) + R.middle + R.tail

def edgeKey (x y : Nat) : Nat × Nat :=
  if x < y then (x,y) else (y,x)

def markedEdge (m j t : Nat) : Nat × Nat :=
  if t < 3 then edgeKey (4*j) (4*j+1+t)
  else
    let a := t-3
    let b := if j+1=m then (if a=0 then 0 else 3-a) else a
    edgeKey (4*j+1+a) (4*((j+1)%m)+1+b)

def adjacent (m u v : Nat) : Bool :=
  let j := u/4
  let k := v/4
  let a := u%4
  let b := v%4
  let swing := fun t => if t=1 then 1 else 5-t
  if j = k then (a==0 && b != 0) || (b==0 && a != 0)
  else
    a != 0 && b != 0 &&
      ((j+1==k && a==b) || (k+1==j && a==b) ||
       (j+1==m && k==0 && swing a == b) || (k+1==m && j==0 && swing b == a))

def legal (m : Nat) (A B : Nat × Nat) (x y : Nat) : Bool :=
  adjacent m x y && edgeKey x y != A && edgeKey x y != B

def chainOK (P : Nat → Nat → Bool) : List Nat → Bool
  | x::y::q => P x y && chainOK P (y::q)
  | _ => true

def distinct : List Nat → Bool
  | [] => true
  | x::q => (!q.contains x) && distinct q

def on (u : Nat) (e : Nat × Nat) : Bool := (u==e.1 || u==e.2)

def test (same : Bool) (e f : Nat) (R : Row) : Bool :=
  let m := mOf same R
  let A := markedEdge m 1 e
  let B := markedEdge m (if same then 1 else 2+R.middle) f
  let p := R.route
  A != B && decide (4*m-1 ≤ p.length) && p.all (fun u => decide (u<4*m)) &&
  distinct p && chainOK (legal m A B) p &&
  match p.head?,p.getLast? with
  | some x,some y => (on x A && on y B) || (on x B && on y A)
  | _,_ => false

def expected (same : Bool) : List (Nat × Nat) :=
  if same then [(0,3),(0,5),(0,7)]
  else (List.range 8).flatMap fun g =>
    ((List.range 7).map Nat.succ).filterMap fun c =>
      if (g+c)%2=0 ∧ g+c≥2 then some (g,c) else none

theorem distinct_sound : ∀ p : List Nat, distinct p = true → p.Nodup
  | [],_ => by simp
  | x::q,h => by
    have facts : x ∉ q ∧ distinct q = true := by simpa [distinct] using h
    exact List.nodup_cons.mpr ⟨facts.1,distinct_sound q facts.2⟩

theorem chain_sound (P : Nat → Nat → Bool) :
    ∀ p : List Nat, chainOK P p = true → chain (fun x y => P x y = true) p
  | [],_ => trivial
  | [_],_ => trivial
  | x::y::q,h => by
    have facts : P x y = true ∧ chainOK P (y::q) = true := by simpa [chainOK] using h
    exact ⟨facts.1,chain_sound _ _ facts.2⟩

theorem scaled_path {same e f R} (h : test same e f R = true) :
    let m := mOf same R
    let A := markedEdge m 1 e
    let B := markedEdge m (if same then 1 else 2+R.middle) f
    ∃ x y, R.route.Nodup ∧ R.route.head? = some x ∧ R.route.getLast? = some y ∧
      4*m-1 ≤ R.route.length ∧ (∀ u ∈ R.route, u < 4*m) ∧
      chain (fun u v => legal m A B u v = true) R.route ∧
      ((on x A = true ∧ on y B = true) ∨ (on x B = true ∧ on y A = true)) := by
  let p := R.route
  let m := mOf same R
  let A := markedEdge m 1 e
  let B := markedEdge m (if same then 1 else 2+R.middle) f
  change (A != B && decide (4*m-1 ≤ p.length) && p.all (fun u => decide (u<4*m)) &&
    distinct p && chainOK (legal m A B) p &&
    (match p.head?,p.getLast? with
    | some x,some y => (on x A && on y B) || (on x B && on y A)
    | _,_ => false)) = true at h
  cases hx : p.head? <;> cases hy : p.getLast? <;>
    simp [hx,hy,and_assoc] at h
  rename_i x y
  exact ⟨x,y,distinct_sound p h.2.2.2.1,rfl,rfl,h.2.1,h.2.2.1,
    chain_sound _ _ h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem expected_contains {same : Bool} {g c : Nat} (hc : 1 ≤ c ∧ c ≤ 7)
    (h : if same then g=0 ∧ 3 ≤ c ∧ c%2=1 else g ≤ 7 ∧ g+c≥2 ∧ (g+c)%2=0) :
    (g,c) ∈ expected same := by
  cases same
  · have hh : g≤7 ∧ g+c≥2 ∧ (g+c)%2=0 := h
    apply List.mem_flatMap.mpr
    refine ⟨g,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨c,?_ , by simp [hh.2.1,hh.2.2]⟩
    exact List.mem_map.mpr ⟨c-1,List.mem_range.mpr (by omega),by omega⟩
  · have hh : g=0 ∧ 3 ≤ c ∧ c%2=1 := h
    have cc : c=3 ∨ c=5 ∨ c=7 := by omega
    rcases cc with rfl|rfl|rfl <;> simp [expected,hh.1]

#print axioms scaled_path
#print axioms expected_contains
end FlowerCertificates
end LongCyclePartite