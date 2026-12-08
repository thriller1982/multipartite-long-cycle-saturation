import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q8_12 : qGoal base v8 e12 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

theorem q8_13 : qGoal base v8 e13 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

theorem q8_14 : qGoal base v8 e14 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q8_15 : qGoal base v8 e15 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v15, v17, v14, v16, v13])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e21, e17, e19, e16, e18]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
