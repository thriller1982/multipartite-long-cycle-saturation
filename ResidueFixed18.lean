import ResidueFixedBase

namespace LongCyclePartite.TwinTransfer.ResidueGap.Fixed18

def edges : Array (Fin 18 × Fin 18) := #[
  (⟨0, by decide⟩, ⟨1, by decide⟩),
  (⟨1, by decide⟩, ⟨2, by decide⟩),
  (⟨2, by decide⟩, ⟨3, by decide⟩),
  (⟨4, by decide⟩, ⟨6, by decide⟩),
  (⟨5, by decide⟩, ⟨7, by decide⟩),
  (⟨6, by decide⟩, ⟨8, by decide⟩),
  (⟨4, by decide⟩, ⟨7, by decide⟩),
  (⟨5, by decide⟩, ⟨8, by decide⟩),
  (⟨0, by decide⟩, ⟨5, by decide⟩),
  (⟨1, by decide⟩, ⟨6, by decide⟩),
  (⟨2, by decide⟩, ⟨7, by decide⟩),
  (⟨3, by decide⟩, ⟨8, by decide⟩),
  (⟨9, by decide⟩, ⟨10, by decide⟩),
  (⟨10, by decide⟩, ⟨11, by decide⟩),
  (⟨11, by decide⟩, ⟨12, by decide⟩),
  (⟨13, by decide⟩, ⟨15, by decide⟩),
  (⟨14, by decide⟩, ⟨16, by decide⟩),
  (⟨15, by decide⟩, ⟨17, by decide⟩),
  (⟨13, by decide⟩, ⟨16, by decide⟩),
  (⟨14, by decide⟩, ⟨17, by decide⟩),
  (⟨9, by decide⟩, ⟨14, by decide⟩),
  (⟨10, by decide⟩, ⟨15, by decide⟩),
  (⟨11, by decide⟩, ⟨16, by decide⟩),
  (⟨12, by decide⟩, ⟨17, by decide⟩),
  (⟨0, by decide⟩, ⟨9, by decide⟩),
  (⟨3, by decide⟩, ⟨12, by decide⟩),
  (⟨4, by decide⟩, ⟨13, by decide⟩)
]

def table (i : Fin 27) : Fin 18 × Fin 18 :=
  edges[i.val]'(by simp [edges])

def base (ok : validTable table=true) : Base 18 27 :=
  baseOfTable (by decide) (by decide) table ok

#print axioms base
end LongCyclePartite.TwinTransfer.ResidueGap.Fixed18
