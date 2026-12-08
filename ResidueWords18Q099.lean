import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q14_18 : qGoal base v14 e18 :=
  qIndexed_sound base (p:=[v14, v16, v11, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17, v15, v13])
    (q:=[e16, e22, e13, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23, e17, e15]) (by decide)

theorem q14_19 : qGoal base v14 e19 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v10, v9, v0, v1, v2, v7, v4, v6, v8, v3, v12, v17])
    (q:=[e16, e18, e15, e21, e12, e24, e0, e1, e10, e6, e3, e5, e11, e25, e23]) (by decide)

theorem q14_20 : qGoal base v14 e20 :=
  qIndexed_sound base (p:=[v14, v16, v13, v15, v10, v11, v12, v3, v2, v1, v6, v4, v7, v5, v0, v9])
    (q:=[e16, e18, e15, e21, e13, e14, e25, e2, e1, e9, e3, e6, e4, e8, e24]) (by decide)

theorem q14_21 : qGoal base v14 e21 :=
  qIndexed_sound base (p:=[v14, v16, v11, v12, v17, v15, v13, v4, v6, v8, v5, v7, v2, v1, v0, v9, v10])
    (q:=[e16, e22, e14, e23, e17, e15, e26, e3, e5, e7, e4, e10, e1, e0, e24, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
