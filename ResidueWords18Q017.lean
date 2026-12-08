import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q2_14 : qGoal base v2 e14 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v17, v15, v13, v16, v14, v9, v10, v11])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e23, e17, e15, e18, e16, e20, e12, e13]) (by decide)

theorem q2_15 : qGoal base v2 e15 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v15, v17, v14, v16, v13])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e21, e17, e19, e16, e18]) (by decide)

theorem q2_16 : qGoal base v2 e16 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v16, v13, v15, v10, v9, v14])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e22, e18, e15, e21, e12, e20]) (by decide)

theorem q2_17 : qGoal base v2 e17 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v6, v8, v3, v12, v11, v10, v9, v14, v16, v13, v15])
    (q:=[e1, e0, e8, e4, e6, e3, e5, e11, e25, e14, e13, e12, e20, e16, e18, e15]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
