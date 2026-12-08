import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q0_16 : qGoal base v0 e16 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v16, v11, v12, v17, v15, v10, v9, v14])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e18, e22, e14, e23, e17, e21, e12, e20]) (by decide)

theorem q0_17 : qGoal base v0 e17 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v16, v11, v12, v17, v14, v9, v10, v15])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e18, e22, e14, e23, e19, e20, e12, e21]) (by decide)

theorem q0_18 : qGoal base v0 e18 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v12, v11, v10, v9, v14, v16])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e23, e14, e13, e12, e20, e16]) (by decide)

theorem q0_19 : qGoal base v0 e19 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v10, v9, v14, v16, v11, v12, v17])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e21, e12, e20, e16, e22, e14, e23]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
