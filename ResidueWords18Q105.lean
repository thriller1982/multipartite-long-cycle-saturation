import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q15_15 : qGoal base v15 e15 :=
  qIndexed_sound base (p:=[v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13])
    (q:=[e17, e19, e16, e22, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26]) (by decide)

theorem q15_16 : qGoal base v15 e16 :=
  qIndexed_sound base (p:=[v15, v13, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v14])
    (q:=[e15, e18, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e19]) (by decide)

theorem q15_17 : qGoal base v15 e17 :=
  qIndexed_sound base (p:=[v15, v13, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17])
    (q:=[e15, e18, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23]) (by decide)

theorem q15_18 : qGoal base v15 e18 :=
  qIndexed_sound base (p:=[v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16])
    (q:=[e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14, e23, e19, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
