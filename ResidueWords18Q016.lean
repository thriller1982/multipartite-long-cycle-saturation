import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q2_10 : qGoal base v2 e10 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v8, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7])
    (q:=[e1, e0, e8, e7, e11, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6]) (by decide)

theorem q2_11 : qGoal base v2 e11 :=
  qIndexed_sound base (p:=[v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v5, v0, v1, v6, v8])
    (q:=[e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6, e4, e8, e0, e9, e5]) (by decide)

theorem q2_12 : qGoal base v2 e12 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20]) (by decide)

theorem q2_13 : qGoal base v2 e13 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
