import FlowerGapSplice

namespace LongCyclePartite.FlowerBase.InsertPath

open LowerPath (degreeAt hit neighborsIn degree_eq_neighborsIn neighborsIn_nodup mem_neighborsIn
  sub_length_left_nodup sum_hit_present)

variable {V : Type} [BEq V] [LawfulBEq V]

theorem steps_nodup {p : List V} (nd : p.Nodup) : (steps p).Nodup := by
  induction p with
  | nil => simp [steps]
  | cons a t ih =>
    cases t with
    | nil => simp [steps]
    | cons b t =>
      obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
      exact List.nodup_cons.mpr ⟨fun h => nm (steps_endpoints h).1,ih nn⟩

theorem steps_oriented {p : List V} (nd : p.Nodup) (x y : V)
    (m : (x,y)∈steps p) : (y,x)∉steps p := by
  intro r
  induction p with
  | nil => cases m
  | cons a t ih =>
    cases t with
    | nil => cases m
    | cons b t =>
      obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp m with h|m <;> rcases List.mem_cons.mp r with f|r
      · have xa : x=a := congrArg Prod.fst h
        have xb : x=b := congrArg Prod.snd f
        exact nm (xa.symm.trans xb ▸ List.mem_cons_self _ _)
      · have xa : x=a := congrArg Prod.fst h
        exact nm (xa ▸ (steps_endpoints r).2)
      · have ya : y=a := congrArg Prod.fst f
        exact nm (ya ▸ (steps_endpoints m).2)
      · exact ih nn m r

theorem steps_no_loop {p : List V} (nd : p.Nodup) : ∀ ed∈steps p, ed.1≠ed.2 := by
  rintro ⟨a,b⟩ m e
  change a=b at e
  subst b
  exact steps_oriented nd a a m m

private theorem hit_flip (a b : V) : hit a b=hit b a := by
  by_cases h : a=b
  · subst b; rfl
  · simp [hit,h,Ne.symm h]

theorem degree_plus_ends {p : List V} {a b x : V}
    (h : p.head?=some a) (t : p.getLast?=some b) :
    degreeAt (steps p) x+hit x a+hit x b=2*(p.map (fun v => hit v x)).sum := by
  induction p generalizing a with
  | nil => cases h
  | cons u q ih =>
    have e : u=a := Option.some.inj h
    subst u
    cases q with
    | nil =>
      have e : a=b := Option.some.inj t
      subst b
      change 0+hit x a+hit x a=2*(hit a x+0)
      rw [hit_flip x a]
      omega
    | cons u q =>
      have t' : (u::q).getLast?=some b := by simpa using t
      have step := ih rfl t'
      change hit x a+hit x u+degreeAt (steps (u::q)) x+hit x a+hit x b =
        2*(hit a x+((u::q).map (fun v => hit v x)).sum)
      rw [hit_flip x a]
      omega

theorem internal_degree_two {p : List V} {a b x : V} (nd : p.Nodup)
    (h : p.head?=some a) (t : p.getLast?=some b) (xm : x∈p) (xa : x≠a) (xb : x≠b) :
    degreeAt (steps p) x=2 := by
  have g := degree_plus_ends (x:=x) h t
  rw [sum_hit_present nd xm] at g
  simpa [hit,xa,xb] using g

def picked (p : List V) (x y : V) : Bool := (steps p).contains (x,y) || (steps p).contains (y,x)

theorem picked_iff {p : List V} {x y : V} :
    picked p x y=true ↔ (x,y)∈steps p ∨ (y,x)∈steps p := by
  simp [picked]

theorem degree_as_filter_roster {p : List V} (pn : p.Nodup) {x : V} {N : List V}
    (nn : N.Nodup) (incl : ∀ y, picked p x y=true → y∈N) :
    degreeAt (steps p) x=(N.filter (picked p x)).length := by
  let L := neighborsIn (steps p) x
  let M := N.filter (picked p x)
  have ln : L.Nodup := neighborsIn_nodup (steps_nodup pn) (steps_oriented pn) x
  have mn : M.Nodup := nn.filter _
  have mem {y : V} : y∈L ↔ y∈M := by
    constructor
    · intro h
      have p := picked_iff.mpr (mem_neighborsIn.mp h)
      exact List.mem_filter.mpr ⟨incl y p,p⟩
    · intro h
      exact mem_neighborsIn.mpr (picked_iff.mp (List.mem_filter.mp h).2)
  have eq := Nat.le_antisymm (sub_length_left_nodup ln (fun {x} h => mem.mp h))
    (sub_length_left_nodup mn (fun {x} h => mem.mpr h))
  rw [degree_eq_neighborsIn (steps_no_loop pn)]
  exact eq

theorem not_two_omissions {p roster : List V} (pn : p.Nodup) (rn : roster.Nodup)
    (sub : ∀ x∈p,x∈roster) (near : roster.length≤p.length+1)
    {x y : V} (xr : x∈roster) (yr : y∈roster) (xy : x≠y)
    (xx : x∉p) (yy : y∉p) : False := by
  have yy' : y∈roster.erase x := (List.mem_erase_of_ne xy.symm).mpr yr
  have sub' : ∀ {z}, z∈p → z∈(roster.erase x).erase y := by
    intro z zm
    have neX : z≠x := fun e => xx (e ▸ zm)
    have neY : z≠y := fun e => yy (e ▸ zm)
    exact (List.mem_erase_of_ne neY).mpr ((List.mem_erase_of_ne neX).mpr (sub z zm))
  have num := sub_length_left_nodup pn @sub'
  rw [List.length_erase_of_mem yy',List.length_erase_of_mem xr] at num
  have ge := LowerPath.two_members_length rn xr yr xy
  omega

#print axioms internal_degree_two
#print axioms degree_as_filter_roster
#print axioms not_two_omissions
end LongCyclePartite.FlowerBase.InsertPath