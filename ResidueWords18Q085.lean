import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q12_16 : qGoal base v12 e16 :=
  qIndexed_sound base (p:=[v12, v11, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v15, v17, v14])
    (q:=[e14, e22, e18, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e21, e17, e19]) (by decide)

theorem q12_17 : qGoal base v12 e17 :=
  qIndexed_sound base (p:=[v12, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15])
    (q:=[e23, e19, e16, e22, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15]) (by decide)

theorem q12_18 : qGoal base v12 e18 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16])
    (q:=[e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16]) (by decide)

theorem q12_19 : qGoal base v12 e19 :=
  qIndexed_sound base (p:=[v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v16, v14])
    (q:=[e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e22, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
