FROM python:3.12-slim
WORKDIR /app
ENV PYTHONDONTWRITEBYTECODE=1 MPLCONFIGDIR=/tmp/matplotlib
USER 10001
COPY dats_escape.py ./
CMD ["python", "dats_escape.py", "--sim"]
