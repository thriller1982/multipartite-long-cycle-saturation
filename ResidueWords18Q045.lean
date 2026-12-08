import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q6_18 : qGoal base v6 e18 :=
  qIndexed_sound base (p:=[v6, v4, v13, v15, v17, v14, v9, v0, v1, v2, v7, v5, v8, v3, v12, v11, v16])
    (q:=[e3, e26, e15, e17, e19, e20, e24, e0, e1, e10, e4, e7, e11, e25, e14, e22]) (by decide)

theorem q6_19 : qGoal base v6 e19 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v15, v13, v16, v11, v12, v17])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e21, e15, e18, e22, e14, e23]) (by decide)

theorem q6_20 : qGoal base v6 e20 :=
  qIndexed_sound base (p:=[v6, v4, v7, v2, v1, v0, v5, v8, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e3, e6, e10, e1, e0, e8, e7, e11, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

theorem q6_21 : qGoal base v6 e21 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v14, v16, v13, v15, v17, v12, v11, v10])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e20, e16, e18, e15, e17, e23, e14, e13]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
