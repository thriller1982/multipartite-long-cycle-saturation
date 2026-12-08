import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q17_17 : qGoal base v17 e17 :=
  qIndexed_sound base (p:=[v17, v14, v16, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v10, v15])
    (q:=[e19, e16, e18, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e13, e21]) (by decide)

theorem q17_18 : qGoal base v17 e18 :=
  qIndexed_sound base (p:=[v17, v15, v13, v4, v6, v8, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v16])
    (q:=[e17, e15, e26, e3, e5, e7, e8, e0, e1, e2, e25, e14, e13, e12, e20, e16]) (by decide)

theorem q17_19 : qGoal base v17 e19 :=
  qIndexed_sound base (p:=[v17, v15, v13, v16, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v14])
    (q:=[e17, e15, e18, e22, e14, e25, e2, e1, e9, e3, e6, e4, e8, e24, e20]) (by decide)

theorem q17_20 : qGoal base v17 e20 :=
  qIndexed_sound base (p:=[v17, v14, v16, v13, v15, v10, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e19, e16, e18, e15, e21, e13, e14, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
