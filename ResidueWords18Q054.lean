import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q8_0 : qGoal base v8 e0 :=
  qIndexed_sound base (p:=[v8, v6, v1, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v5, v0])
    (q:=[e5, e9, e1, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26, e6, e4, e8]) (by decide)

theorem q8_1 : qGoal base v8 e1 :=
  qIndexed_sound base (p:=[v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v7, v5, v0, v1])
    (q:=[e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e10, e4, e8, e0]) (by decide)

theorem q8_2 : qGoal base v8 e2 :=
  qIndexed_sound base (p:=[v8, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v1, v0, v5, v7, v2])
    (q:=[e11, e25, e14, e13, e12, e20, e19, e17, e15, e26, e3, e9, e0, e8, e4, e10]) (by decide)

theorem q8_3 : qGoal base v8 e3 :=
  qIndexed_sound base (p:=[v8, v6, v1, v0, v5, v7, v2, v3, v12, v11, v10, v9, v14, v17, v15, v13, v4])
    (q:=[e5, e9, e0, e8, e4, e10, e2, e25, e14, e13, e12, e20, e19, e17, e15, e26]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
