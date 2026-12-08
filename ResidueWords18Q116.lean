import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q17_5 : qGoal base v17 e5 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v7, v4, v6])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e1, e0, e8, e4, e6, e3]) (by decide)

theorem q17_6 : qGoal base v17 e6 :=
  qIndexed_sound base (p:=[v17, v15, v10, v9, v0, v1, v2, v3, v12, v11, v16, v13, v4, v6, v8, v5, v7])
    (q:=[e17, e21, e12, e24, e0, e1, e2, e25, e14, e22, e18, e26, e3, e5, e7, e4]) (by decide)

theorem q17_7 : qGoal base v17 e7 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v1, v0, v5, v7, v4, v6, v8])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e1, e0, e8, e4, e6, e3, e5]) (by decide)

theorem q17_8 : qGoal base v17 e8 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v7, v5, v8, v6, v1, v0])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e10, e4, e7, e5, e9, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
