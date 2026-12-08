import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q17_1 : qGoal base v17 e1 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v7, v4, v6, v8, v5, v0, v1])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e10, e6, e3, e5, e7, e8, e0]) (by decide)

theorem q17_2 : qGoal base v17 e2 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q17_3 : qGoal base v17 e3 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v1, v6, v8, v5, v7, v4])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e1, e9, e5, e7, e4, e6]) (by decide)

theorem q17_4 : qGoal base v17 e4 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v14, v9, v10, v11, v12, v3, v2, v7, v4, v6, v1, v0, v5])
    (q:=[e17, e15, e18, e16, e20, e12, e13, e14, e25, e2, e10, e6, e3, e9, e0, e8]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
