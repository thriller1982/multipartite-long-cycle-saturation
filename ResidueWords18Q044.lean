import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q6_14 : qGoal base v6 e14 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v0, v1, v2, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e3, e6, e4, e8, e0, e1, e2, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q6_15 : qGoal base v6 e15 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18]) (by decide)

theorem q6_16 : qGoal base v6 e16 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v14])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e22, e18, e15, e17, e19]) (by decide)

theorem q6_17 : qGoal base v6 e17 :=
  qIndexed_sound base (p:=[v6, v4, v7, v5, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13, v15])
    (q:=[e3, e6, e4, e7, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18, e15]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
