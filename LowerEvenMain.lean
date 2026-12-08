import LowerEvenBridgeContact
import Twin20Theorem
import LowerExactCount

namespace LongCyclePartite
namespace LowerPath

private theorem close_block_cycle {k n ell : Nat}
    {G : HostSubgraph k n} {A : CoreV k n → Prop}
    (sat : saturated G ell) (cycle : longCycle (Induced G.adj A) ell) : False := by
  obtain ⟨p,x,y,nd,c,h,t,z,l,sz⟩ := cycle
  exact sat.1 ⟨p,x,y,nd,chain_mono (fun e => e.1) _ c,h,t,z.1,l,sz⟩

theorem two_color_even_attachment_impossible {k n ell : Nat}
    {G : HostSubgraph k n} (sat : saturated G ell) (el : 16≤ell)
    {A : CoreV k n → Prop} (bm : MaximalRobust G.adj A) (has : HasThree A)
    {x b : CoreV k n} (xo : ¬A x) (ba : A b) (bridge : Bridge G.adj x b)
    (third : ∀ y, A y → x.1≠y.1)
    (even : ∃ t, ell=2*t)
    (alt : ∀ {i j}, Induced G.adj A i j → Alternates (Induced G.adj A) (coreHigh G A) i j) :
    False := by
  classical
  let B := Induced G.adj A
  let f := coreHigh G A
  have ir : ∀ {i j}, G.adj i j → i≠j := fun e h => G.partite e (congrArg Prod.fst h)
  have sym : ∀ {i j}, B i j → B j i := fun e => ⟨G.symmetric e.1,e.2.2,e.2.1⟩
  by_cases lo : LowAt B b
  · obtain ⟨y,z,by',_,_⟩ := lo
    obtain ⟨p,nd,ch,h,t,pl⟩ := bridge_contact_missing_path sat bm xo ba by'.2.2 bridge
      (third y by'.2.2) (ir by'.1).symm (by omega)
    have evenP := alternating_even_count f p (chain_mono @alt p ch) h t (alt by').2
    obtain ⟨k,ek⟩ := even
    have length : ell≤p.length := by omega
    exact close_block_cycle sat ⟨p,b,y,nd,ch,h,t,sym by',length,by omega⟩
  · obtain ⟨r,s,ra,sa,br,bs,rs⟩ := two_other_points has b
    obtain ⟨z,w,za,wa,bz,bw,zw⟩ := at_least_two_neighbors bm.1 @ir ba ra sa br bs rs
    have bz' : B b z := ⟨bz,ba,za⟩
    have bh : f b=true := coreHigh_iff.mpr ⟨ba,lo⟩
    have zf : f z=false := by
      cases g : f z
      · rfl
      · exact False.elim ((alt bz').2 (bh.trans g.symm))
    have lz := (coreLow_iff za).mp zf
    obtain ⟨y,zy,pair⟩ := low_spec lz (sym bz')
    have yA := zy.2.2
    obtain ⟨p,nd,ch,h,t,pl⟩ := bridge_contact_missing_path sat bm xo ba yA bridge
      (third y yA) pair.1.symm (by omega)
    have nz : z∉p := by
      intro zp
      have form := pair_inside_two @sym pair (ir bz).symm (ir zy.1) nd ch h t zp
      rw [form] at pl
      simp at pl
      omega
    have q := Alternating.nodup_add_last p z nz nd
    have cp := chain_append_one ch t (sym zy)
    have ph : (p++[z]).head?=some b := by
      cases p with
      | nil => cases h
      | cons x r => exact h
    have pt : (p++[z]).getLast?=some z := by rw [List.getLast?_append]; rfl
    exact close_block_cycle sat ⟨p++[z],b,z,q,cp,ph,pt,sym bz',
      by simp; omega,by simp; omega⟩

theorem even_excess_strict {k n s : Nat}
    (G : HostSubgraph k n) (sat : saturated G (4*s))
    (hk : 3≤k) (hs : 4≤s) (room : 4*s≤k*n)
    (es : List (CoreV k n×CoreV k n)) (exactE : ExactEdges G es) :
    k*n+s+1≤es.length := by
  have el : 16≤4*s := by omega
  have prior := quarter_lower_bound G sat el hk room es exactE
  apply Classical.byContradiction
  intro small
  have eq : es.length=k*n+s := by omega
  have hn : 0<n := by
    by_cases h : n=0
    · simp [h] at room
      omega
    · omega
  let L : List (CoreV k n) := OddHost.verts
  have vn : L.Nodup := EdgeLists.prod_nd (Alternating.enum_nodup _) (Alternating.enum_nodup _)
  have all : ∀ x, x∈L := OddHost.mem_verts
  have lc : L.length=k*n := by simp [L,OddHost.verts,Alternating.enum_length]
  have r : 4*s≤L.length := by rwa [lc]
  have budget : es.length=L.length+s := by rwa [lc]
  obtain ⟨A,bm,ht,large,five,low,⟨Q⟩⟩ :=
    actual_even_candidate G sat rfl el hk hn vn all r exactE budget
  have no := tight_no_double_threads sat rfl el (by omega) hn bm ht vn all large five low exactE budget Q
  have mh := tight_all_high_same_part sat rfl el (by omega) hn bm ht vn all large five low exactE budget Q no
  obtain ⟨tight,rank,cube⟩ := tight_true_cubic_and_no_extra_block_rank sat rfl el (by omega) hn bm ht vn all
    large five low exactE budget Q no
  have alt : ∀ {a b}, Induced G.adj A a b → Alternates (Induced G.adj A) (coreHigh G A) a b :=
    fun e => tight_core_alternates exactE no all mh e
  have ml := tight_all_low_same_part sat el bm ht vn all tight exactE no @alt cube
  have Bbridge : ∀ {i j}, G.adj i j → ¬(A i ∧ A j) → Bridge G.adj i j :=
    fun e q => equal_rank_external_edges_are_bridges G sat (by omega) hn ht vn all exactE rank e q
  let X := highListOf G A L
  have xf : 5≤X.length := five
  obtain ⟨a,am,_⟩ := exists_outside_roster (r:=[]) (show X.Nodup from (inside_nd vn _).filter _) (by simp; omega)
  obtain ⟨b,bm₀⟩ := low
  obtain ⟨c,cm,exclude⟩ := exists_outside_roster (r:=[a.1,b.1])
    (Alternating.enum_nodup k) (by simp [Alternating.enum_length]; omega)
  let x : CoreV k n := (c,⟨0,hn⟩)
  have third : ∀ y, A y → x.1≠y.1 := by
    intro y ya e
    by_cases yl : LowAt (Induced G.adj A) y
    · have ym := mem_low_list.mpr ⟨all y,ya,yl⟩
      exact exclude (by simp [show c=b.1 from e.trans (ml y ym b bm₀)])
    · have ym := mem_high_list.mpr ⟨all y,ya,yl⟩
      exact exclude (by simp [show c=a.1 from e.trans (mh y ym a am)])
  obtain ⟨d,da,db⟩ := third_vertex_bridge_contact G sat (by omega) (by omega) hn
    (mem_high_list.mp am).2.1 third @Bbridge
  exact two_color_even_attachment_impossible sat el bm ht (fun h => third x h rfl) da db
    third ⟨2*s,by omega⟩ @alt

theorem even_excess_edgeCount {k n s : Nat}
    (G : HostSubgraph k n) (sat : saturated G (4*s))
    (hk : 3≤k) (hs : 4≤s) (room : 4*s≤k*n) :
    k*n+s+1≤edgeCount G :=
  even_excess_strict G sat hk hs room _ (canonicalEdges_exact G)

theorem petersen_twin20_exact {n : Nat} (hn : 14≤n) :
    (∃ G : HostSubgraph 3 n, saturated G 20 ∧ edgeCount G=3*n+6) ∧
      (∀ G : HostSubgraph 3 n, saturated G 20 → 3*n+6≤edgeCount G) := by
  constructor
  · obtain ⟨G,e,sat,ex,le⟩ := Twin20.petersen_twin_upper hn
    exact ⟨G,sat,(exact_edgeCount_unique ex).symm.trans le⟩
  · intro G sa
    exact even_excess_edgeCount (s:=5) G sa (by decide) (by decide) (by omega)

#print axioms even_excess_strict
#print axioms even_excess_edgeCount
#print axioms petersen_twin20_exact
end LowerPath
end LongCyclePartite