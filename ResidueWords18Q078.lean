import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q11_15 : qGoal base v11 e15 :=
  qIndexed_sound base (p:=[v11, v10, v15, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v14, v16, v13])
    (q:=[e13, e21, e17, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e20, e16, e18]) (by decide)

theorem q11_16 : qGoal base v11 e16 :=
  qIndexed_sound base (p:=[v11, v16, v13, v15, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v14])
    (q:=[e22, e18, e15, e21, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e19]) (by decide)

theorem q11_17 : qGoal base v11 e17 :=
  qIndexed_sound base (p:=[v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v14, v16, v13, v15])
    (q:=[e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e19, e16, e18, e15]) (by decide)

theorem q11_18 : qGoal base v11 e18 :=
  qIndexed_sound base (p:=[v11, v16, v14, v17, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9, v10, v15, v13])
    (q:=[e22, e16, e19, e23, e25, e2, e1, e9, e3, e6, e4, e8, e24, e12, e21, e15]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
