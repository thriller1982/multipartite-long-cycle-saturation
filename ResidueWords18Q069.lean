import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q10_6 : qGoal base v10 e6 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v7])
    (q:=[e12, e20, e16, e22, e14, e23, e17, e15, e26, e3, e5, e7, e8, e0, e1, e10]) (by decide)

theorem q10_7 : qGoal base v10 e7 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v1, v0, v5, v7, v4, v6, v8])
    (q:=[e12, e20, e16, e18, e15, e17, e23, e25, e2, e1, e0, e8, e4, e6, e3, e5]) (by decide)

theorem q10_8 : qGoal base v10 e8 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0])
    (q:=[e12, e20, e16, e22, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0]) (by decide)

theorem q10_9 : qGoal base v10 e9 :=
  qIndexed_sound base (p:=[v10, v9, v14, v16, v13, v15, v17, v12, v3, v2, v7, v4, v6, v8, v5, v0, v1])
    (q:=[e12, e20, e16, e18, e15, e17, e23, e25, e2, e10, e6, e3, e5, e7, e8, e0]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
