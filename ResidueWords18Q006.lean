import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q0_24 : qGoal base v0 e24 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9])
    (q:=[e0, e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12]) (by decide)

theorem q0_25 : qGoal base v0 e25 :=
  qIndexed_sound base (p:=[v0, v9, v10, v11, v12, v17, v14, v16, v13, v4, v6, v1, v2, v7, v5, v8, v3])
    (q:=[e24, e12, e13, e14, e23, e19, e16, e18, e26, e3, e9, e1, e10, e4, e7, e11]) (by decide)

theorem q0_26 : qGoal base v0 e26 :=
  qIndexed_sound base (p:=[v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v1, v6, v8, v5, v7, v4])
    (q:=[e24, e12, e13, e22, e18, e15, e17, e23, e25, e2, e1, e9, e5, e7, e4, e6]) (by decide)

theorem q1_0 : qGoal base v1 e0 :=
  qIndexed_sound base (p:=[v1, v2, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0])
    (q:=[e1, e2, e11, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
