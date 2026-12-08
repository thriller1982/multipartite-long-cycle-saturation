import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q1_21 : qGoal base v1 e21 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

theorem q1_22 : qGoal base v1 e22 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e0, e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q1_23 : qGoal base v1 e23 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12])
    (q:=[e0, e8, e4, e10, e2, e11, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14]) (by decide)

theorem q1_24 : qGoal base v1 e24 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9])
    (q:=[e0, e8, e4, e10, e2, e11, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
