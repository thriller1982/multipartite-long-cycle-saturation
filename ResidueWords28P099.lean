import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p11_12 : pGoal base e11 e12 :=
  pIndexed_sound base (p:=[v3, v10, v14, v18, v16, v17, v13, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v6, v8, v5, v7, v2, v1, v0, v9])
    (q:=[e40, e13, e19, e22, e21, e18, e15, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e3, e5, e7, e4, e10, e1, e0, e39]) (by decide)

theorem p11_13 : pGoal base e11 e13 :=
  pIndexed_sound base (p:=[v3, v2, v1, v0, v5, v8, v6, v4, v11, v26, v24, v25, v9, v13, v12, v14, v18, v22, v20, v21, v17, v16, v19, v23, v27, v10])
    (q:=[e2, e1, e0, e8, e7, e5, e3, e41, e37, e34, e33, e36, e12, e15, e16, e19, e25, e28, e27, e24, e21, e23, e26, e32, e38]) (by decide)

theorem p11_14 : pGoal base e11 e14 :=
  pIndexed_sound base (p:=[v3, v10, v27, v23, v20, v21, v25, v24, v26, v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v0, v1, v2, v7, v5, v8, v6, v4, v11])
    (q:=[e40, e38, e32, e29, e27, e30, e33, e34, e31, e25, e19, e16, e17, e20, e23, e21, e18, e12, e39, e0, e1, e10, e4, e7, e5, e3, e41]) (by decide)

theorem p11_15 : pGoal base e11 e15 :=
  pIndexed_sound base (p:=[v3, v10, v14, v18, v16, v17, v13, v9, v0, v1, v2, v7, v5, v8, v6, v4, v11, v26, v22, v20, v21, v25, v24, v27, v23, v19, v15, v12])
    (q:=[e40, e13, e19, e22, e21, e18, e12, e39, e0, e1, e10, e4, e7, e5, e3, e41, e37, e31, e28, e27, e30, e33, e35, e32, e26, e20, e17]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
