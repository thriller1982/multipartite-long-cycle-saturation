import FlowerCertificateModel

namespace LongCyclePartite.FlowerCertificates

structure QRow where
  middle : Nat
  tail : Nat
  route : List Nat

def qPairKey (R : QRow) : Nat×Nat := (R.middle,R.tail)
def qM (mode : Nat) (R : QRow) : Nat := (if mode=0 then 2 else 3)+R.middle+R.tail
def qOld (mode v : Nat) (R : QRow) : Nat := 4*(if mode=2 then 2+R.middle else 1)+v
def qEdge (mode e : Nat) (R : QRow) : Nat×Nat :=
  markedEdge (qM mode R) (if mode=1 then 2+R.middle else 1) e

def legalOne (m : Nat) (e : Nat×Nat) (u v : Nat) : Bool :=
  adjacent m u v && edgeKey u v != e

def testQ (mode v e : Nat) (R : QRow) : Bool :=
  let m := qM mode R
  let x := qOld mode v R
  let b := qEdge mode e R
  let p := R.route
  decide (4*m-(if on x b then 1 else 0)≤p.length) &&
    p.all (fun u => decide (u<4*m)) && distinct p && chainOK (legalOne m b) p &&
    match p.head?,p.getLast? with
    | some a,some t => (a==x && on t b) || (t==x && on a b)
    | _,_ => false

def expectedQ (mode : Nat) : List (Nat×Nat) :=
  if mode=0 then [(0,3),(0,5),(0,7)] else
    (List.range 8).flatMap fun g =>
      ((List.range 7).map Nat.succ).filterMap fun c =>
        if (g+c)%2=0 ∧ g+c≥2 then some (g,c) else none

theorem q_scaled_path {mode v e R} (h : testQ mode v e R = true) :
    let m := qM mode R
    let x := qOld mode v R
    let b := qEdge mode e R
    ∃ a t, R.route.Nodup ∧ R.route.head? = some a ∧ R.route.getLast? = some t ∧
      4*m-(if on x b then 1 else 0)≤R.route.length ∧ (∀ u ∈ R.route, u<4*m) ∧
      chain (fun u v => legalOne m b u v=true) R.route ∧
        ((a=x ∧ on t b=true) ∨ (t=x ∧ on a b=true)) := by
  let m := qM mode R
  let x := qOld mode v R
  let b := qEdge mode e R
  let p := R.route
  change (decide (4*m-(if on x b then 1 else 0)≤p.length) &&
    p.all (fun u => decide (u<4*m)) && distinct p && chainOK (legalOne m b) p &&
    (match p.head?,p.getLast? with
    | some a,some t => (a==x && on t b) || (t==x && on a b)
    | _,_ => false)) = true at h
  cases hx : p.head? <;> cases hy : p.getLast? <;> simp [hx,hy,and_assoc] at h
  rename_i a t
  exact ⟨a,t,distinct_sound p h.2.2.1,rfl,rfl,h.1,h.2.1,chain_sound _ _ h.2.2.2.1,h.2.2.2.2⟩

#print axioms q_scaled_path
end LongCyclePartite.FlowerCertificates