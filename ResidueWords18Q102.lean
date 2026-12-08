import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q15_3 : qGoal base v15 e3 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6]) (by decide)

theorem q15_4 : qGoal base v15 e4 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v5])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e10, e6, e3, e5, e7]) (by decide)

theorem q15_5 : qGoal base v15 e5 :=
  qIndexed_sound base (p:=[v15, v13, v16, v14, v17, v12, v11, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v6])
    (q:=[e15, e18, e16, e19, e23, e14, e13, e12, e24, e0, e1, e2, e11, e7, e4, e6, e3]) (by decide)

theorem q15_6 : qGoal base v15 e6 :=
  qIndexed_sound base (p:=[v15, v13, v4, v6, v8, v5, v0, v9, v10, v11, v16, v14, v17, v12, v3, v2, v7])
    (q:=[e15, e26, e3, e5, e7, e8, e24, e12, e13, e22, e16, e19, e23, e25, e2, e10]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
