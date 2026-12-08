import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q0_20 : qGoal base v0 e20 :=
  qIndexed_sound base (p:=[v0, v9, v10, v11, v12, v3, v2, v1, v6, v8, v5, v7, v4, v13, v15, v17, v14])
    (q:=[e24, e12, e13, e14, e25, e2, e1, e9, e5, e7, e4, e6, e26, e15, e17, e19]) (by decide)

theorem q0_21 : qGoal base v0 e21 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v12, v11, v16, v14, v9, v10])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e23, e14, e22, e16, e20, e12]) (by decide)

theorem q0_22 : qGoal base v0 e22 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v16, v14, v9, v10, v15, v17, v12, v11])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e18, e16, e20, e12, e21, e17, e23, e14]) (by decide)

theorem q0_23 : qGoal base v0 e23 :=
  qIndexed_sound base (p:=[v0, v9, v10, v11, v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v3, v12])
    (q:=[e24, e12, e13, e22, e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e2, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
