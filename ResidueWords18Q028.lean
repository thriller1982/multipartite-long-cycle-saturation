import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q4_4 : qGoal base v4 e4 :=
  qIndexed_sound base (p:=[v4, v7, v2, v1, v6, v8, v3, v12, v11, v10, v15, v13, v16, v14, v9, v0, v5])
    (q:=[e6, e10, e1, e9, e5, e11, e25, e14, e13, e21, e15, e18, e16, e20, e24, e8]) (by decide)

theorem q4_5 : qGoal base v4 e5 :=
  qIndexed_sound base (p:=[v4, v6, v1, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v7, v5, v8])
    (q:=[e3, e9, e0, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2, e10, e4, e7]) (by decide)

theorem q4_6 : qGoal base v4 e6 :=
  qIndexed_sound base (p:=[v4, v6, v8, v5, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v2, v7])
    (q:=[e3, e5, e7, e8, e24, e12, e13, e22, e18, e15, e17, e23, e25, e2, e10]) (by decide)

theorem q4_7 : qGoal base v4 e7 :=
  qIndexed_sound base (p:=[v4, v6, v1, v2, v7, v5, v0, v9, v10, v11, v16, v13, v15, v17, v12, v3, v8])
    (q:=[e3, e9, e1, e10, e4, e8, e24, e12, e13, e22, e18, e15, e17, e23, e25, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
