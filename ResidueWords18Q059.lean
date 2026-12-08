import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q8_20 : qGoal base v8 e20 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

theorem q8_21 : qGoal base v8 e21 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

theorem q8_22 : qGoal base v8 e22 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q8_23 : qGoal base v8 e23 :=
  qIndexed_sound base (p:=[v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v5, v7, v2, v3, v12])
    (q:=[e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e8, e4, e10, e2, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
