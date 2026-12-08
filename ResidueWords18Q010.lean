import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q1_13 : qGoal base v1 e13 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v17, v14, v9, v10])
    (q:=[e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e17, e19, e20, e12]) (by decide)

theorem q1_14 : qGoal base v1 e14 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e0, e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q1_15 : qGoal base v1 e15 :=
  qIndexed_sound base (p:=[v1, v0, v5, v8, v6, v4, v7, v2, v3, v12, v11, v10, v15, v17, v14, v16, v13])
    (q:=[e0, e8, e7, e5, e3, e6, e10, e2, e25, e14, e13, e21, e17, e19, e16, e18]) (by decide)

theorem q1_16 : qGoal base v1 e16 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v11, v10, v9, v14])
    (q:=[e0, e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e22, e13, e12, e20]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
