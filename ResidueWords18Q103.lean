import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q15_7 : qGoal base v15 e7 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v6, v4, v7, v2, v3, v8])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e9, e3, e6, e10, e2, e11]) (by decide)

theorem q15_8 : qGoal base v15 e8 :=
  qIndexed_sound base (p:=[v15, v13, v16, v11, v10, v9, v14, v17, v12, v3, v2, v7, v5, v8, v6, v1, v0])
    (q:=[e15, e18, e22, e13, e12, e20, e19, e23, e25, e2, e10, e4, e7, e5, e9, e0]) (by decide)

theorem q15_9 : qGoal base v15 e9 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v5, v7, v4, v6, v8, v3, v2, v1])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e8, e4, e6, e3, e5, e11, e2, e1]) (by decide)

theorem q15_10 : qGoal base v15 e10 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v6, v4, v7, v5, v8, v3, v2])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e9, e3, e6, e4, e7, e11, e2]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
