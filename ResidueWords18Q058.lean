import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q8_16 : qGoal base v8 e16 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v16, v13, v15, v10, v9, v14])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e22, e18, e15, e21, e12, e20]) (by decide)

theorem q8_17 : qGoal base v8 e17 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v16, v13, v15])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e12, e20, e16, e18, e15]) (by decide)

theorem q8_18 : qGoal base v8 e18 :=
  qIndexed_sound base (p:=[v8, v6, v1, v0, v9, v10, v11, v12, v3, v2, v7, v4, v13, v15, v17, v14, v16])
    (q:=[e5, e9, e0, e24, e12, e13, e14, e25, e2, e10, e6, e26, e15, e17, e19, e16]) (by decide)

theorem q8_19 : qGoal base v8 e19 :=
  qIndexed_sound base (p:=[v8, v6, v4, v7, v5, v0, v1, v2, v3, v12, v11, v10, v9, v14, v16, v13, v15, v17])
    (q:=[e5, e3, e6, e4, e8, e0, e1, e2, e25, e14, e13, e12, e20, e16, e18, e15, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
