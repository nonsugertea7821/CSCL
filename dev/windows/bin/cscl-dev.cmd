@echo off
powershell.exe -NoProfile -ExecutionPolicy RemoteSigned -File "%~dp0..\cscl-dev.ps1" %*
