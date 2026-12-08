import Odd19NoLong

namespace LongCyclePartite.Odd19

def color {k : Nat} (hk : 3≤k) (v : Fin 25) : Fin k :=
  if lo : v.val<10 then ⟨0,by omega⟩ else
    ⟨(v.val-10)%(k-1)+1,by
      have m := Nat.mod_lt (v.val-10) (show 0<k-1 by omega)
      omega⟩

def offset {k : Nat} (v : Fin 25) : Nat :=
  if v.val<10 then v.val else (v.val-10)/(k-1)

def embed {k n : Nat} (hk : 3≤k) (hn : 10≤n) (v : Fin 25) : Vertex k n :=
  (color hk v,⟨offset (k:=k) v,by
    unfold offset
    split
    · omega
    · have h := v.isLt
      have m := Nat.div_mul_le_self (v.val-10) (k-1)
      have lo : 2*((v.val-10)/(k-1))≤(k-1)*((v.val-10)/(k-1)) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm] at m
      omega⟩)

theorem color_zero {k : Nat} (hk : 3≤k) (v : Fin 25) :
    (color hk v).val=0 ↔ v.val<10 := by
  by_cases h : v.val<10
  · simp [color,h]
  · simp [color,h]

theorem embed_injective {k n : Nat} {hk : 3≤k} {hn : 10≤n} {a b : Fin 25}
    (eq : embed hk hn a=embed hk hn b) : a=b := by
  have co : (color hk a).val=(color hk b).val := congrArg (fun x : Vertex k n => x.1.val) eq
  have po : offset (k:=k) a=offset (k:=k) b := congrArg (fun x : Vertex k n => x.2.val) eq
  have h : a.val<10 ↔ b.val<10 := by rw [←color_zero hk a,←color_zero hk b,co]
  apply Fin.ext
  by_cases aa : a.val<10
  · have bb := h.mp aa
    simpa [offset,aa,bb] using po
  · have bb : ¬b.val<10 := fun m => aa (h.mpr m)
    have ca : (a.val-10)%(k-1)=(b.val-10)%(k-1) := by
      simp [color,aa,bb] at co
      omega
    have cp : (a.val-10)/(k-1)=(b.val-10)/(k-1) := by simpa [offset,aa,bb] using po
    have da := Nat.mod_add_div (a.val-10) (k-1)
    have db := Nat.mod_add_div (b.val-10) (k-1)
    rw [ca,cp] at da
    omega

theorem color_partite {k : Nat} (hk : 3≤k) {a b : Fin 25} (e : adj a b) :
    color hk a≠color hk b := by
  intro eq
  have co : (color hk a).val=(color hk b).val := congrArg Fin.val eq
  have h : a.val<10 ↔ b.val<10 := by rw [←color_zero hk a,←color_zero hk b,co]
  have no := (edgeOk_adj e).1
  apply no
  by_cases aa : a.val<10
  · have bb := h.mp aa
    simp [highFlag,aa,bb]
  · have bb : ¬b.val<10 := fun m => aa (h.mpr m)
    simp [highFlag,aa,bb]

def support {k : Nat} (hk : 3≤k) (ub : k≤15) (c : Fin k) : Fin 25 :=
  if z : c.val=0 then ⟨10+(k-1),by omega⟩ else
    ⟨10+c.val%(k-1),by
      have m := Nat.mod_lt c.val (show 0<k-1 by omega)
      omega⟩

theorem support_mid {k : Nat} (hk : 3≤k) (ub : k≤15) (c : Fin k) :
    10≤(support hk ub c).val := by
  unfold support
  split <;> simp

private theorem mod_class_inj {k a b : Nat} (hk : 3≤k)
    (pa : 0<a) (pb : 0<b) (an : a<k) (bn : b<k)
    (eq : a%(k-1)=b%(k-1)) : a=b := by
  by_cases a₀ : a<k-1 <;> by_cases b₀ : b<k-1
  · simpa [Nat.mod_eq_of_lt a₀,Nat.mod_eq_of_lt b₀] using eq
  · have eb : b=k-1 := by omega
    rw [eb,Nat.mod_self,Nat.mod_eq_of_lt a₀] at eq
    omega
  · have ea : a=k-1 := by omega
    rw [ea,Nat.mod_self,Nat.mod_eq_of_lt b₀] at eq
    omega
  · omega

theorem support_inj {k : Nat} {hk : 3≤k} {ub : k≤15} {c d : Fin k}
    (e : support hk ub c=support hk ub d) : c=d := by
  have uv := congrArg Fin.val e
  apply Fin.ext
  have a := c.isLt
  have b := d.isLt
  by_cases zc : c.val=0 <;> by_cases zd : d.val=0
  · omega
  · have h := Nat.mod_lt d.val (show 0<k-1 by omega)
    simp [support,zc,zd] at uv
    omega
  · have h := Nat.mod_lt c.val (show 0<k-1 by omega)
    simp [support,zc,zd] at uv
    omega
  · simp [support,zc,zd] at uv
    exact mod_class_inj hk (by omega) (by omega) a b uv

theorem support_elsewhere {k : Nat} (hk : 3≤k) (ub : k≤15) (c : Fin k) :
    color hk (support hk ub c)≠c := by
  intro e
  have ee := congrArg Fin.val e
  have aa := c.isLt
  by_cases zc : c.val=0
  · have h := (color_zero hk _).mp (ee.trans zc)
    have m := support_mid hk ub c
    omega
  · have m := Nat.mod_lt c.val (show 0<k-1 by omega)
    have h : ¬(support hk ub c).val<10 := by have := support_mid hk ub c; omega
    unfold color at ee
    rw [dif_neg h] at ee
    change ((support hk ub c).val-10)%(k-1)+1=c.val at ee
    have g : (support hk ub c).val=10+c.val%(k-1) := by simp [support,zc]
    have strip : (support hk ub c).val-10=c.val%(k-1) := by omega
    rw [strip,Nat.mod_eq_of_lt m] at ee
    by_cases t : c.val<k-1
    · rw [Nat.mod_eq_of_lt t] at ee
      omega
    · have vv : c.val=k-1 := by omega
      rw [vv,Nat.mod_self] at ee
      omega

#print axioms embed_injective
#print axioms support_elsewhere
end LongCyclePartite.Odd19