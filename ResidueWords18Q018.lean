import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q2_18 : qGoal base v2 e18 :=
  qIndexed_sound base (p:=[v2, v1, v0, v9, v10, v11, v12, v3, v8, v5, v7, v4, v13, v15, v17, v14, v16])
    (q:=[e1, e0, e24, e12, e13, e14, e25, e11, e7, e4, e6, e26, e15, e17, e19, e16]) (by decide)

theorem q2_19 : qGoal base v2 e19 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13, v15, v17])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e12, e20, e16, e18, e15, e17]) (by decide)

theorem q2_20 : qGoal base v2 e20 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v14, v17, v15, v10, v9])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e16, e19, e17, e21, e12]) (by decide)

theorem q2_21 : qGoal base v2 e21 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
