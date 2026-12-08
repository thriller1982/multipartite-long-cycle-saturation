import FlowerCertSame01
import FlowerCertSame02
import FlowerCertSame03
import FlowerCertSame04
import FlowerCertSame05
import FlowerCertSame12
import FlowerCertSame13
import FlowerCertSame14
import FlowerCertSame15
import FlowerCertSame23
import FlowerCertSame24
import FlowerCertSame25
import FlowerCertSame34
import FlowerCertSame35
import FlowerCertSame45
import FlowerCertSplit00
import FlowerCertSplit01
import FlowerCertSplit02
import FlowerCertSplit03
import FlowerCertSplit04
import FlowerCertSplit05
import FlowerCertSplit10
import FlowerCertSplit11
import FlowerCertSplit12
import FlowerCertSplit13
import FlowerCertSplit14
import FlowerCertSplit15
import FlowerCertSplit20
import FlowerCertSplit21
import FlowerCertSplit22
import FlowerCertSplit23
import FlowerCertSplit24
import FlowerCertSplit25
import FlowerCertSplit30
import FlowerCertSplit31
import FlowerCertSplit32
import FlowerCertSplit33
import FlowerCertSplit34
import FlowerCertSplit35
import FlowerCertSplit40
import FlowerCertSplit41
import FlowerCertSplit42
import FlowerCertSplit43
import FlowerCertSplit44
import FlowerCertSplit45
import FlowerCertSplit50
import FlowerCertSplit51
import FlowerCertSplit52
import FlowerCertSplit53
import FlowerCertSplit54
import FlowerCertSplit55
namespace LongCyclePartite.FlowerCertificates
private theorem cases6 (x : Nat) (b : x < 6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
theorem shards (s : Bool) (e f : Nat) (eb : e<6) (fb : f<6) (o : s=true → e<f) :
    ∃ rs : List Row, rs.map pairKey = expected s ∧
      ∀ r ∈ rs, test s e f r = true := by
  cases s with
  | false =>
    rcases cases6 e eb with rfl|rfl|rfl|rfl|rfl|rfl
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨Split00.rows,Split00.keys,Split00.checked⟩
      · exact ⟨Split01.rows,Split01.keys,Split01.checked⟩
      · exact ⟨Split02.rows,Split02.keys,Split02.checked⟩
      · exact ⟨Split03.rows,Split03.keys,Split03.checked⟩
      · exact ⟨Split04.rows,Split04.keys,Split04.checked⟩
      · exact ⟨Split05.rows,Split05.keys,Split05.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨Split10.rows,Split10.keys,Split10.checked⟩
      · exact ⟨Split11.rows,Split11.keys,Split11.checked⟩
      · exact ⟨Split12.rows,Split12.keys,Split12.checked⟩
      · exact ⟨Split13.rows,Split13.keys,Split13.checked⟩
      · exact ⟨Split14.rows,Split14.keys,Split14.checked⟩
      · exact ⟨Split15.rows,Split15.keys,Split15.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨Split20.rows,Split20.keys,Split20.checked⟩
      · exact ⟨Split21.rows,Split21.keys,Split21.checked⟩
      · exact ⟨Split22.rows,Split22.keys,Split22.checked⟩
      · exact ⟨Split23.rows,Split23.keys,Split23.checked⟩
      · exact ⟨Split24.rows,Split24.keys,Split24.checked⟩
      · exact ⟨Split25.rows,Split25.keys,Split25.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨Split30.rows,Split30.keys,Split30.checked⟩
      · exact ⟨Split31.rows,Split31.keys,Split31.checked⟩
      · exact ⟨Split32.rows,Split32.keys,Split32.checked⟩
      · exact ⟨Split33.rows,Split33.keys,Split33.checked⟩
      · exact ⟨Split34.rows,Split34.keys,Split34.checked⟩
      · exact ⟨Split35.rows,Split35.keys,Split35.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨Split40.rows,Split40.keys,Split40.checked⟩
      · exact ⟨Split41.rows,Split41.keys,Split41.checked⟩
      · exact ⟨Split42.rows,Split42.keys,Split42.checked⟩
      · exact ⟨Split43.rows,Split43.keys,Split43.checked⟩
      · exact ⟨Split44.rows,Split44.keys,Split44.checked⟩
      · exact ⟨Split45.rows,Split45.keys,Split45.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨Split50.rows,Split50.keys,Split50.checked⟩
      · exact ⟨Split51.rows,Split51.keys,Split51.checked⟩
      · exact ⟨Split52.rows,Split52.keys,Split52.checked⟩
      · exact ⟨Split53.rows,Split53.keys,Split53.checked⟩
      · exact ⟨Split54.rows,Split54.keys,Split54.checked⟩
      · exact ⟨Split55.rows,Split55.keys,Split55.checked⟩
  | true =>
    rcases cases6 e eb with rfl|rfl|rfl|rfl|rfl|rfl
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · have ho := o rfl; omega
      · exact ⟨Same01.rows,Same01.keys,Same01.checked⟩
      · exact ⟨Same02.rows,Same02.keys,Same02.checked⟩
      · exact ⟨Same03.rows,Same03.keys,Same03.checked⟩
      · exact ⟨Same04.rows,Same04.keys,Same04.checked⟩
      · exact ⟨Same05.rows,Same05.keys,Same05.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · exact ⟨Same12.rows,Same12.keys,Same12.checked⟩
      · exact ⟨Same13.rows,Same13.keys,Same13.checked⟩
      · exact ⟨Same14.rows,Same14.keys,Same14.checked⟩
      · exact ⟨Same15.rows,Same15.keys,Same15.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · exact ⟨Same23.rows,Same23.keys,Same23.checked⟩
      · exact ⟨Same24.rows,Same24.keys,Same24.checked⟩
      · exact ⟨Same25.rows,Same25.keys,Same25.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · exact ⟨Same34.rows,Same34.keys,Same34.checked⟩
      · exact ⟨Same35.rows,Same35.keys,Same35.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · exact ⟨Same45.rows,Same45.keys,Same45.checked⟩
    · rcases cases6 f fb with rfl|rfl|rfl|rfl|rfl|rfl
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega
      · have ho := o rfl; omega

theorem finite_coverage (s : Bool) (e f g c : Nat) (eb : e<6) (fb : f<6)
    (o : s=true → e<f) (cb : 1≤c ∧ c≤7)
    (admissible : if s then g=0 ∧ 3≤c ∧ c%2=1 else g≤7 ∧ g+c≥2 ∧ (g+c)%2=0) :
    ∃ r : Row, r.middle=g ∧ r.tail=c ∧ test s e f r = true := by
  obtain ⟨rs,keys,checked⟩ := shards s e f eb fb o
  have existsR : (g,c) ∈ rs.map pairKey := keys.symm ▸ expected_contains cb admissible
  obtain ⟨r,rm,re⟩ := List.mem_map.mp existsR
  exact ⟨r,congrArg Prod.fst re,congrArg Prod.snd re,checked r rm⟩
#print axioms finite_coverage
end LongCyclePartite.FlowerCertificates
