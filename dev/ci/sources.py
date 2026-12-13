from pathlib import Path


def repair_inputs():
    return [Path("Cargo.toml"), Path("package.json"), Path("rust-toolchain.toml"),
            Path("Dockerfile"), Path("build.rs"), *Path("src").rglob("*.rs"),
            *Path("tests").glob("*.rs"), Path("repair/Dockerfile"), Path("repair/backport.sha256")]
