import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q16_12 : qGoal base v16 e12 :=
  qIndexed_sound base (p:=[v16, v17, v13, v12, v15, v19, v23, v27, v24, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10, v14, v18, v22, v20, v21, v25, v9])
    (q:=[e21, e18, e15, e17, e20, e26, e32, e35, e34, e37, e41, e3, e5, e7, e8, e0, e1, e2, e40, e13, e19, e25, e28, e27, e30, e36]) (by decide)

theorem q16_13 : qGoal base v16 e13 :=
  qIndexed_sound base (p:=[v16, v17, v13, v9, v25, v21, v20, v22, v18, v14, v12, v15, v19, v23, v27, v24, v26, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10])
    (q:=[e21, e18, e12, e36, e30, e27, e28, e25, e19, e16, e17, e20, e26, e32, e35, e34, e37, e41, e3, e5, e7, e8, e0, e1, e2, e40]) (by decide)

theorem q16_14 : qGoal base v16 e14 :=
  qIndexed_sound base (p:=[v16, v17, v13, v9, v25, v21, v20, v23, v19, v15, v12, v14, v18, v22, v26, v24, v27, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11])
    (q:=[e21, e18, e12, e36, e30, e27, e29, e26, e20, e17, e16, e19, e25, e31, e34, e35, e38, e40, e2, e1, e0, e8, e7, e5, e3, e41]) (by decide)

theorem q16_15 : qGoal base v16 e15 :=
  qIndexed_sound base (p:=[v16, v17, v13, v9, v25, v21, v20, v22, v18, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v26, v24, v27, v23, v19, v15, v12])
    (q:=[e21, e18, e12, e36, e30, e27, e28, e25, e19, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41, e37, e34, e35, e32, e26, e20, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
