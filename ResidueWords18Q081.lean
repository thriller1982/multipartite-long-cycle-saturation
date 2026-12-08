import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q12_0 : qGoal base v12 e0 :=
  qIndexed_sound base (p:=[v12, v3, v2, v1, v6, v8, v5, v7, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0])
    (q:=[e25, e2, e1, e9, e5, e7, e4, e6, e26, e15, e17, e19, e16, e22, e13, e12, e24]) (by decide)

theorem q12_1 : qGoal base v12 e1 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q12_2 : qGoal base v12 e2 :=
  qIndexed_sound base (p:=[v12, v3, v8, v6, v4, v13, v15, v17, v14, v16, v11, v10, v9, v0, v5, v7, v2])
    (q:=[e25, e11, e5, e3, e26, e15, e17, e19, e16, e22, e13, e12, e24, e8, e4, e10]) (by decide)

theorem q12_3 : qGoal base v12 e3 :=
  qIndexed_sound base (p:=[v12, v3, v2, v1, v6, v8, v5, v0, v9, v10, v11, v16, v14, v17, v15, v13, v4])
    (q:=[e25, e2, e1, e9, e5, e7, e8, e24, e12, e13, e22, e16, e19, e17, e15, e26]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
