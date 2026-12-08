import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q7_11 : qGoal base v7 e11 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2]) (by decide)

theorem q7_12 : qGoal base v7 e12 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24]) (by decide)

theorem q7_13 : qGoal base v7 e13 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v12, v3, v2, v1, v0, v9, v10])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e14, e25, e2, e1, e0, e24, e12]) (by decide)

theorem q7_14 : qGoal base v7 e14 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v12, v3, v2, v1, v0, v9, v14, v16, v11])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e23, e25, e2, e1, e0, e24, e20, e16, e22]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
