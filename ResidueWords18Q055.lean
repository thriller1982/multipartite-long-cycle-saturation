import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q8_4 : qGoal base v8 e4 :=
  qIndexed_sound base (p:=[v8, v5, v0, v1, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v7])
    (q:=[e7, e8, e0, e9, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e10]) (by decide)

theorem q8_5 : qGoal base v8 e5 :=
  qIndexed_sound base (p:=[v8, v5, v7, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v6])
    (q:=[e7, e4, e6, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e9]) (by decide)

theorem q8_6 : qGoal base v8 e6 :=
  qIndexed_sound base (p:=[v8, v6, v4, v13, v15, v17, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v7])
    (q:=[e5, e3, e26, e15, e17, e19, e20, e12, e13, e14, e25, e2, e1, e0, e8, e4]) (by decide)

theorem q8_7 : qGoal base v8 e7 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v2, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5])
    (q:=[e5, e3, e6, e10, e2, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
