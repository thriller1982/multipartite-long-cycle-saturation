import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q12_12 : qGoal base v12 e12 :=
  qIndexed_sound base (p:=[v12, v11, v10, v15, v17, v14, v16, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9])
    (q:=[e14, e13, e21, e17, e19, e16, e18, e26, e3, e5, e7, e4, e10, e1, e0, e24]) (by decide)

theorem q12_13 : qGoal base v12 e13 :=
  qIndexed_sound base (p:=[v12, v11, v16, v14, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10])
    (q:=[e14, e22, e16, e19, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12]) (by decide)

theorem q12_14 : qGoal base v12 e14 :=
  qIndexed_sound base (p:=[v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v14, v16, v11])
    (q:=[e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e20, e16, e22]) (by decide)

theorem q12_15 : qGoal base v12 e15 :=
  qIndexed_sound base (p:=[v12, v11, v16, v14, v17, v15, v10, v9, v0, v1, v2, v3, v8, v5, v7, v4, v13])
    (q:=[e14, e22, e16, e19, e17, e21, e12, e24, e0, e1, e2, e11, e7, e4, e6, e26]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
