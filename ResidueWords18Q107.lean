import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q15_23 : qGoal base v15 e23 :=
  qIndexed_sound base (p:=[v15, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10, v11, v12])
    (q:=[e17, e19, e16, e18, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12, e13, e14]) (by decide)

theorem q15_24 : qGoal base v15 e24 :=
  qIndexed_sound base (p:=[v15, v13, v16, v11, v10, v9, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0])
    (q:=[e15, e18, e22, e13, e12, e20, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8]) (by decide)

theorem q15_25 : qGoal base v15 e25 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11]) (by decide)

theorem q15_26 : qGoal base v15 e26 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
