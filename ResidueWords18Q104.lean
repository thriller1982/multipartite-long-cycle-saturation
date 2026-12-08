import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q15_11 : qGoal base v15 e11 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v6, v8, v5, v7, v2, v3])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e9, e5, e7, e4, e10, e2]) (by decide)

theorem q15_12 : qGoal base v15 e12 :=
  qIndexed_sound base (p:=[v15, v10, v11, v12, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9])
    (q:=[e21, e13, e14, e23, e19, e16, e18, e26, e3, e5, e7, e4, e10, e1, e0, e24]) (by decide)

theorem q15_13 : qGoal base v15 e13 :=
  qIndexed_sound base (p:=[v15, v10, v9, v14, v17, v12, v3, v2, v1, v0, v5, v8, v6, v4, v13, v16, v11])
    (q:=[e21, e12, e20, e19, e23, e25, e2, e1, e0, e8, e7, e5, e3, e26, e18, e22]) (by decide)

theorem q15_14 : qGoal base v15 e14 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v11])
    (q:=[e15, e18, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
