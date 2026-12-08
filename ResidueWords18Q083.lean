import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q12_8 : qGoal base v12 e8 :=
  qIndexed_sound base (p:=[v12, v3, v2, v1, v6, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0])
    (q:=[e25, e2, e1, e9, e5, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24]) (by decide)

theorem q12_9 : qGoal base v12 e9 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q12_10 : qGoal base v12 e10 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v5, v0, v1, v6, v8, v3, v2])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e6, e4, e8, e0, e9, e5, e11, e2]) (by decide)

theorem q12_11 : qGoal base v12 e11 :=
  qIndexed_sound base (p:=[v12, v3, v2, v1, v0, v9, v10, v11, v16, v14, v17, v15, v13, v4, v7, v5, v8])
    (q:=[e25, e2, e1, e0, e24, e12, e13, e22, e16, e19, e17, e15, e26, e6, e4, e7]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
