import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q12_4 : qGoal base v12 e4 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v2, v3, v8, v6, v1, v0, v5])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e6, e10, e2, e11, e5, e9, e0, e8]) (by decide)

theorem q12_5 : qGoal base v12 e5 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v7, v2, v3, v8, v5, v0, v1, v6])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e6, e10, e2, e11, e7, e8, e0, e9]) (by decide)

theorem q12_6 : qGoal base v12 e6 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v8, v3, v2, v1, v0, v5, v7])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e3, e5, e11, e2, e1, e0, e8, e4]) (by decide)

theorem q12_7 : qGoal base v12 e7 :=
  qIndexed_sound base (p:=[v12, v11, v10, v9, v14, v17, v15, v13, v4, v6, v1, v0, v5, v7, v2, v3, v8])
    (q:=[e14, e13, e12, e20, e19, e17, e15, e26, e3, e9, e0, e8, e4, e10, e2, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
