import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q0_12 : qGoal base v0 e12 :=
  qIndexed_sound base (p:=[v0, v9, v14, v16, v13, v4, v6, v1, v2, v7, v5, v8, v3, v12, v17, v15, v10])
    (q:=[e24, e20, e16, e18, e26, e3, e9, e1, e10, e4, e7, e11, e25, e23, e17, e21]) (by decide)

theorem q0_13 : qGoal base v0 e13 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v12, v11, v16, v14, v9, v10])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e23, e14, e22, e16, e20, e12]) (by decide)

theorem q0_14 : qGoal base v0 e14 :=
  qIndexed_sound base (p:=[v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e0, e1, e10, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q0_15 : qGoal base v0 e15 :=
  qIndexed_sound base (p:=[v0, v9, v10, v11, v16, v14, v17, v12, v3, v2, v1, v6, v8, v5, v7, v4, v13])
    (q:=[e24, e12, e13, e22, e16, e19, e23, e25, e2, e1, e9, e5, e7, e4, e6, e26]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
