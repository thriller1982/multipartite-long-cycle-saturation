import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q0_8 : qGoal base v0 e8 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v5])
    (q:=[e0, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e7]) (by decide)

theorem q0_9 : qGoal base v0 e9 :=
  qIndexed_sound base (p:=[v0, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v5, v8, v6])
    (q:=[e0, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6, e4, e7, e5]) (by decide)

theorem q0_10 : qGoal base v0 e10 :=
  qIndexed_sound base (p:=[v0, v1, v6, v8, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2])
    (q:=[e0, e9, e5, e7, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2]) (by decide)

theorem q0_11 : qGoal base v0 e11 :=
  qIndexed_sound base (p:=[v0, v1, v2, v7, v5, v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3])
    (q:=[e0, e1, e10, e4, e7, e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
