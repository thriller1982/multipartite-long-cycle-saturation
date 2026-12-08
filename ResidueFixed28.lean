import ResidueFixedBase

namespace LongCyclePartite.TwinTransfer.ResidueGap.Fixed28

private def readBlock0 (k : Nat) : Fin 28×Fin 28 :=
  (if k<7 then (if k<3 then (if k<1 then (⟨0,by decide⟩,⟨1,by decide⟩) else (if k<2 then (⟨1,by decide⟩,⟨2,by decide⟩) else (⟨2,by decide⟩,⟨3,by decide⟩))) else (if k<5 then (if k<4 then (⟨4,by decide⟩,⟨6,by decide⟩) else (⟨5,by decide⟩,⟨7,by decide⟩)) else (if k<6 then (⟨6,by decide⟩,⟨8,by decide⟩) else (⟨4,by decide⟩,⟨7,by decide⟩)))) else (if k<10 then (if k<8 then (⟨5,by decide⟩,⟨8,by decide⟩) else (if k<9 then (⟨0,by decide⟩,⟨5,by decide⟩) else (⟨1,by decide⟩,⟨6,by decide⟩))) else (if k<12 then (if k<11 then (⟨2,by decide⟩,⟨7,by decide⟩) else (⟨3,by decide⟩,⟨8,by decide⟩)) else (if k<13 then (⟨9,by decide⟩,⟨13,by decide⟩) else (⟨10,by decide⟩,⟨14,by decide⟩)))))

private def readBlock1 (k : Nat) : Fin 28×Fin 28 :=
  (if k<21 then (if k<17 then (if k<15 then (⟨11,by decide⟩,⟨15,by decide⟩) else (if k<16 then (⟨12,by decide⟩,⟨13,by decide⟩) else (⟨12,by decide⟩,⟨14,by decide⟩))) else (if k<19 then (if k<18 then (⟨12,by decide⟩,⟨15,by decide⟩) else (⟨13,by decide⟩,⟨17,by decide⟩)) else (if k<20 then (⟨14,by decide⟩,⟨18,by decide⟩) else (⟨15,by decide⟩,⟨19,by decide⟩)))) else (if k<24 then (if k<22 then (⟨16,by decide⟩,⟨17,by decide⟩) else (if k<23 then (⟨16,by decide⟩,⟨18,by decide⟩) else (⟨16,by decide⟩,⟨19,by decide⟩))) else (if k<26 then (if k<25 then (⟨17,by decide⟩,⟨21,by decide⟩) else (⟨18,by decide⟩,⟨22,by decide⟩)) else (if k<27 then (⟨19,by decide⟩,⟨23,by decide⟩) else (⟨20,by decide⟩,⟨21,by decide⟩)))))

private def readBlock2 (k : Nat) : Fin 28×Fin 28 :=
  (if k<35 then (if k<31 then (if k<29 then (⟨20,by decide⟩,⟨22,by decide⟩) else (if k<30 then (⟨20,by decide⟩,⟨23,by decide⟩) else (⟨21,by decide⟩,⟨25,by decide⟩))) else (if k<33 then (if k<32 then (⟨22,by decide⟩,⟨26,by decide⟩) else (⟨23,by decide⟩,⟨27,by decide⟩)) else (if k<34 then (⟨24,by decide⟩,⟨25,by decide⟩) else (⟨24,by decide⟩,⟨26,by decide⟩)))) else (if k<38 then (if k<36 then (⟨24,by decide⟩,⟨27,by decide⟩) else (if k<37 then (⟨9,by decide⟩,⟨25,by decide⟩) else (⟨11,by decide⟩,⟨26,by decide⟩))) else (if k<40 then (if k<39 then (⟨10,by decide⟩,⟨27,by decide⟩) else (⟨0,by decide⟩,⟨9,by decide⟩)) else (if k<41 then (⟨3,by decide⟩,⟨10,by decide⟩) else (⟨4,by decide⟩,⟨11,by decide⟩)))))

def table (i : Fin 42) : Fin 28×Fin 28 :=
  if i.val<14 then readBlock0 i.val
  else if i.val<28 then readBlock1 i.val
  else readBlock2 i.val

def base (ok : validTable table=true) : Base 28 42 :=
  baseOfTable (by decide) (by decide) table ok

#print axioms base
end LongCyclePartite.TwinTransfer.ResidueGap.Fixed28

