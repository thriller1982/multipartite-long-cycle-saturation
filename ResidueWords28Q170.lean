import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q16_8 : qGoal base v16 e8 :=
  qIndexed_sound base (p:=[v16, v18, v14, v12, v15, v19, v23, v20, v22, v26, v11, v4, v7, v5, v8, v6, v1, v2, v3, v10, v27, v24, v25, v21, v17, v13, v9, v0])
    (q:=[e22, e19, e16, e17, e20, e26, e29, e28, e31, e37, e41, e6, e4, e7, e5, e9, e1, e2, e40, e38, e35, e33, e30, e24, e18, e12, e39]) (by decide)

theorem q16_9 : qGoal base v16 e9 :=
  qIndexed_sound base (p:=[v16, v17, v21, v20, v22, v18, v14, v10, v27, v23, v19, v15, v12, v13, v9, v25, v24, v26, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e21, e24, e27, e28, e25, e19, e13, e38, e32, e26, e20, e17, e15, e12, e36, e33, e34, e37, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q16_10 : qGoal base v16 e10 :=
  qIndexed_sound base (p:=[v16, v17, v21, v20, v22, v18, v14, v12, v13, v9, v25, v24, v26, v11, v15, v19, v23, v27, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e21, e24, e27, e28, e25, e19, e16, e15, e12, e36, e33, e34, e37, e14, e20, e26, e32, e38, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q16_11 : qGoal base v16 e11 :=
  qIndexed_sound base (p:=[v16, v17, v13, v9, v0, v1, v2, v7, v5, v8, v6, v4, v11, v26, v24, v25, v21, v20, v22, v18, v14, v12, v15, v19, v23, v27, v10, v3])
    (q:=[e21, e18, e12, e39, e0, e1, e10, e4, e7, e5, e3, e41, e37, e34, e33, e30, e27, e28, e25, e19, e16, e17, e20, e26, e32, e38, e40]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
