import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q5_21 : qGoal base v5 e21 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v14, v16, v13, v15, v17, v12, v11, v10])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e20, e16, e18, e15, e17, e23, e14, e13]) (by decide)

theorem q5_22 : qGoal base v5 e22 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v10, v15, v13, v16, v14, v17, v12, v11])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e12, e21, e15, e18, e16, e19, e23, e14]) (by decide)

theorem q5_23 : qGoal base v5 e23 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v10, v15, v17, v14, v16, v11, v12])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e12, e21, e17, e19, e16, e22, e14]) (by decide)

theorem q5_24 : qGoal base v5 e24 :=
  qIndexed_sound base (p:=[v5, v0, v1, v2, v7, v4, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e8, e0, e1, e10, e6, e3, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
