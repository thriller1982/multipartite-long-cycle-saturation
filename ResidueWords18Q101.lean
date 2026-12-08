import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q14_26 : qGoal base v14 e26 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4])
    (q:=[e16, e18, e15, e17, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6]) (by decide)

theorem q15_0 : qGoal base v15 e0 :=
  qIndexed_sound base (p:=[v15, v13, v16, v11, v10, v9, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e15, e18, e22, e13, e12, e20, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem q15_1 : qGoal base v15 e1 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v5, v7, v2, v3, v8, v6, v1])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e8, e4, e10, e2, e11, e5, e9]) (by decide)

theorem q15_2 : qGoal base v15 e2 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v9, v10, v11, v12, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e15, e18, e16, e20, e12, e13, e14, e25, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
