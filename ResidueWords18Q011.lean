import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q1_17 : qGoal base v1 e17 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v14, v9, v10, v11, v16, v13, v15])
    (q:=[e0, e8, e4, e6, e3, e5, e11, e25, e23, e19, e20, e12, e13, e22, e18, e15]) (by decide)

theorem q1_18 : qGoal base v1 e18 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v16])
    (q:=[e0, e8, e4, e10, e2, e11, e5, e3, e26, e15, e17, e19, e20, e12, e13, e22]) (by decide)

theorem q1_19 : qGoal base v1 e19 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13, v15, v17])
    (q:=[e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e12, e20, e16, e18, e15, e17]) (by decide)

theorem q1_20 : qGoal base v1 e20 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9])
    (q:=[e0, e8, e4, e10, e2, e11, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
