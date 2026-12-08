import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q7_23 : qGoal base v7 e23 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3, v12])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2, e25]) (by decide)

theorem q7_24 : qGoal base v7 e24 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v0])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e0]) (by decide)

theorem q7_25 : qGoal base v7 e25 :=
  qIndexed_sound base (p:=[v7, v5, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v1, v2, v3])
    (q:=[e4, e7, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e0, e1, e2]) (by decide)

theorem q7_26 : qGoal base v7 e26 :=
  qIndexed_sound base (p:=[v7, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13])
    (q:=[e6, e3, e5, e7, e8, e0, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
